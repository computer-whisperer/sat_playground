//! Solver worker threads: pacing (pause / single-step / rate-limited /
//! unlimited), instance rebuilds, and per-frame snapshots for the UI.
//!
//! Same shape as an mlx86 reporter: the solver thread owns the hot loop
//! and periodically publishes into a mutex-guarded snapshot the render
//! thread reads. Plot samples go straight into damascene `SeriesHandle`s
//! (they are Send + Sync appendable).

use std::sync::atomic::{AtomicU32, AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use damascene_core::plot::{Sample, SeriesHandle};

use crate::cdcl::{Cdcl, Event, Status};
use crate::cnf::{Cnf, random_3sat};
use crate::walksat::WalkSat;

#[derive(Clone)]
pub struct Params {
    pub num_vars: usize,
    pub ratio: f64,
    pub instance_seed: u64,
    pub solver_salt: u64,
}

pub struct Control {
    /// Steps per second; 0 = paused, u32::MAX = unlimited.
    pub speed: AtomicU32,
    /// Pending single-step requests (consumed while paused).
    pub step_once: AtomicU32,
    /// Bumped whenever workers should rebuild from `params`.
    pub generation: AtomicU64,
    pub params: Mutex<Params>,
}

impl Control {
    pub fn new(params: Params) -> Arc<Self> {
        Arc::new(Control {
            speed: AtomicU32::new(20),
            step_once: AtomicU32::new(0),
            generation: AtomicU64::new(0),
            params: Mutex::new(params),
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PanelStatus {
    Running,
    Sat,
    Unsat,
}

/// One variable's cell in the grid. `val`: -1 false, 0 unassigned,
/// +1 true. `depth`: 0..1 shading channel (decision depth for CDCL,
/// flip recency for WalkSAT). `decision`: draw a ring.
#[derive(Clone, Copy)]
pub struct Cell {
    pub val: i8,
    pub depth: f32,
    pub decision: bool,
}

#[derive(Clone)]
pub struct PanelSnapshot {
    pub cells: Vec<Cell>,
    pub stats: Vec<(&'static str, String)>,
    pub status: PanelStatus,
    pub headline: String,
    pub steps: u64,
}

impl PanelSnapshot {
    pub fn empty() -> Self {
        PanelSnapshot {
            cells: Vec::new(),
            stats: Vec::new(),
            status: PanelStatus::Running,
            headline: String::new(),
            steps: 0,
        }
    }
}

/// A solver wrapped for the worker loop.
trait Runner {
    fn new(params: &Params, primary: &SeriesHandle, secondary: &SeriesHandle) -> Self;
    /// One observable step. Returns false once halted (SAT/UNSAT).
    fn step(&mut self) -> bool;
    fn publish(&self, snap: &mut PanelSnapshot);
}

/// Appends (x, value) samples, keeping every nth call — the stride
/// doubles as the run grows, bounding series memory while keeping
/// early detail.
struct StridedSeries {
    handle: SeriesHandle,
    stride: u64,
    calls: u64,
    appended: u64,
}

impl StridedSeries {
    fn new(handle: &SeriesHandle) -> Self {
        let handle = handle.clone();
        handle.set(Vec::new());
        StridedSeries { handle, stride: 1, calls: 0, appended: 0 }
    }
    fn push(&mut self, x: u64, value: f64) {
        self.calls += 1;
        if self.calls % self.stride != 0 {
            return;
        }
        self.handle.append(&[Sample::new(x as f64, value)]);
        self.appended += 1;
        if self.appended >= 30_000 {
            self.stride *= 2;
            self.appended = 0;
        }
    }
}

// --- CDCL runner ---

struct CdclRunner {
    solver: Cdcl,
    steps: u64,
    trail_series: StridedSeries,
    conflict_series: StridedSeries,
    headline: String,
    started: Instant,
    finished_in: Option<Duration>,
}

impl Runner for CdclRunner {
    fn new(params: &Params, primary: &SeriesHandle, secondary: &SeriesHandle) -> Self {
        let cnf = instance(params);
        CdclRunner {
            solver: Cdcl::new(&cnf, params.solver_salt),
            steps: 0,
            trail_series: StridedSeries::new(primary),
            conflict_series: StridedSeries::new(secondary),
            headline: "ready".to_string(),
            started: Instant::now(),
            finished_in: None,
        }
    }

    fn step(&mut self) -> bool {
        let event = self.solver.step();
        self.steps += 1;
        let trail = self.solver.trail_len() as f64;
        self.trail_series.push(self.steps, trail);
        match event {
            Event::Decide(lit) => {
                self.headline = format!(
                    "decide {lit} @ level {}",
                    self.solver.decision_level()
                );
            }
            Event::Propagate { implied } if implied > 0 => {
                self.headline = format!("unit propagation implied {implied}");
            }
            Event::Propagate { .. } => {}
            Event::Conflict => {
                self.conflict_series.push(self.steps, trail);
                self.headline = "conflict — analyzing".to_string();
            }
            Event::Backjump { from, to, learned_len } => {
                self.headline =
                    format!("learned {learned_len}-lit clause · backjump L{from} → L{to}");
            }
            Event::Restart => self.headline = "restart (Luby)".to_string(),
            Event::Sat | Event::Unsat => {
                if self.finished_in.is_none() {
                    self.finished_in = Some(self.started.elapsed());
                }
                return false;
            }
        }
        true
    }

    fn publish(&self, snap: &mut PanelSnapshot) {
        let n = self.solver.num_vars();
        let max_level = self.solver.decision_level().max(1) as f32;
        snap.cells.clear();
        for v in 0..n {
            let (val, level, decision) = self.solver.var_state(v);
            snap.cells.push(Cell {
                val: match val {
                    Some(true) => 1,
                    Some(false) => -1,
                    None => 0,
                },
                depth: level as f32 / max_level,
                decision,
            });
        }
        snap.status = match self.solver.status {
            Status::Running => PanelStatus::Running,
            Status::Sat => PanelStatus::Sat,
            Status::Unsat => PanelStatus::Unsat,
        };
        snap.steps = self.steps;
        let s = &self.solver;
        let props_per_decision = s.propagations as f64 / s.decisions.max(1) as f64;
        snap.stats = vec![
            ("decisions", s.decisions.to_string()),
            ("propagations", s.propagations.to_string()),
            ("props/decision", format!("{props_per_decision:.1}")),
            ("conflicts", s.conflicts.to_string()),
            ("learned", s.learned.to_string()),
            ("restarts", s.restarts.to_string()),
            ("trail", format!("{}/{}", s.trail_len(), n)),
        ];
        snap.headline = match (self.solver.status, self.finished_in) {
            (Status::Sat, Some(d)) => format!("satisfying assignment in {d:.1?}"),
            (Status::Unsat, Some(d)) => format!("proved unsatisfiable in {d:.1?}"),
            _ => self.headline.clone(),
        };
    }
}

// --- WalkSAT runner ---

struct WalkSatRunner {
    solver: WalkSat,
    unsat_series: StridedSeries,
    best_series: StridedSeries,
    last_best: usize,
    started: Instant,
    finished_in: Option<Duration>,
}

impl Runner for WalkSatRunner {
    fn new(params: &Params, primary: &SeriesHandle, secondary: &SeriesHandle) -> Self {
        let cnf = instance(params);
        let solver = WalkSat::new(&cnf, params.solver_salt);
        let mut r = WalkSatRunner {
            last_best: solver.best_unsat,
            solver,
            unsat_series: StridedSeries::new(primary),
            best_series: StridedSeries::new(secondary),
            started: Instant::now(),
            finished_in: None,
        };
        r.unsat_series.push(0, r.solver.unsat_count() as f64);
        r.best_series.push(0, r.solver.best_unsat as f64);
        r
    }

    fn step(&mut self) -> bool {
        if !self.solver.step() {
            if self.finished_in.is_none() {
                self.finished_in = Some(self.started.elapsed());
                let x = self.solver.flips;
                self.unsat_series.push(x, 0.0);
                self.best_series.push(x, 0.0);
            }
            return false;
        }
        self.unsat_series
            .push(self.solver.flips, self.solver.unsat_count() as f64);
        if self.solver.best_unsat < self.last_best {
            self.last_best = self.solver.best_unsat;
            self.best_series
                .push(self.solver.flips, self.solver.best_unsat as f64);
        }
        true
    }

    fn publish(&self, snap: &mut PanelSnapshot) {
        let s = &self.solver;
        let n = s.num_vars();
        snap.cells.clear();
        for v in 0..n {
            // Flip-recency heat decaying over ~n/4 flips, so only the
            // currently-contested core glows.
            let age = (s.flips - s.last_flip[v]) as f32;
            let heat = if s.last_flip[v] == 0 {
                0.0
            } else {
                (-age / (0.25 * n as f32)).exp()
            };
            snap.cells.push(Cell {
                val: if s.value(v) { 1 } else { -1 },
                depth: heat,
                decision: false,
            });
        }
        snap.status = if s.solved { PanelStatus::Sat } else { PanelStatus::Running };
        snap.steps = s.flips;
        snap.stats = vec![
            ("flips", s.flips.to_string()),
            ("unsat clauses", s.unsat_count().to_string()),
            ("best ever", s.best_unsat.to_string()),
        ];
        snap.headline = match self.finished_in {
            Some(d) => format!("satisfying assignment in {d:.1?}"),
            None => "flipping — cannot prove UNSAT, only stumble on SAT".to_string(),
        };
    }
}

fn instance(params: &Params) -> Cnf {
    random_3sat(params.num_vars, params.ratio, params.instance_seed)
}

// --- worker loop ---

fn worker<R: Runner>(
    control: Arc<Control>,
    shared: Arc<Mutex<PanelSnapshot>>,
    primary: SeriesHandle,
    secondary: SeriesHandle,
) {
    const TICK: Duration = Duration::from_millis(8);
    let mut my_gen = u64::MAX;
    let mut runner: Option<R> = None;
    let mut running = false;
    let mut carry = 0.0f64;

    loop {
        let generation = control.generation.load(Relaxed);
        if generation != my_gen || runner.is_none() {
            my_gen = generation;
            let params = control.params.lock().unwrap().clone();
            runner = Some(R::new(&params, &primary, &secondary));
            running = true;
            carry = 0.0;
        }
        let r = runner.as_mut().unwrap();

        let speed = control.speed.load(Relaxed);
        if !running || speed == 0 {
            let single_steps = control.step_once.swap(0, Relaxed);
            if running {
                for _ in 0..single_steps {
                    if !r.step() {
                        running = false;
                        break;
                    }
                }
            }
            if single_steps == 0 {
                std::thread::sleep(TICK);
            }
        } else if speed == u32::MAX {
            let deadline = Instant::now() + TICK;
            'burn: while Instant::now() < deadline {
                for _ in 0..512 {
                    if !r.step() {
                        running = false;
                        break 'burn;
                    }
                }
            }
        } else {
            carry += speed as f64 * TICK.as_secs_f64();
            let steps = carry as u64;
            carry -= steps as f64;
            for _ in 0..steps {
                if !r.step() {
                    running = false;
                    break;
                }
            }
            std::thread::sleep(TICK);
        }

        r.publish(&mut shared.lock().unwrap());
    }
}

pub struct Panel {
    pub shared: Arc<Mutex<PanelSnapshot>>,
    pub primary: SeriesHandle,
    pub secondary: SeriesHandle,
}

fn spawn<R: Runner + Send + 'static>(control: &Arc<Control>) -> Panel {
    let shared = Arc::new(Mutex::new(PanelSnapshot::empty()));
    let primary = SeriesHandle::new(Vec::new());
    let secondary = SeriesHandle::new(Vec::new());
    {
        let (control, shared) = (control.clone(), shared.clone());
        let (primary, secondary) = (primary.clone(), secondary.clone());
        std::thread::spawn(move || worker::<R>(control, shared, primary, secondary));
    }
    Panel { shared, primary, secondary }
}

pub fn spawn_cdcl(control: &Arc<Control>) -> Panel {
    spawn::<CdclRunner>(control)
}

pub fn spawn_walksat(control: &Arc<Control>) -> Panel {
    spawn::<WalkSatRunner>(control)
}
