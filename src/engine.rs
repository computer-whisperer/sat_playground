//! Solver worker threads: pacing, instance rebuilds, and per-frame
//! snapshots for the UI.
//!
//! Fair-race pacing: the speed control paces **CDCL** in observable
//! steps/s (so single-stepping stays meaningful), and CDCL publishes its
//! cumulative compute work (clause/literal touches). The WalkSAT worker
//! is a *chaser*: it flips only until its own work counter catches up,
//! so at any instant both solvers have spent roughly the same compute —
//! the analog of comparing metaheuristics by trial count, adapted to
//! solvers whose cost lives in the inner loops rather than a fitness
//! evaluation.

use std::sync::atomic::{AtomicU32, AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use damascene_core::plot::{Sample, SeriesHandle};

use crate::cdcl::{Cdcl, Event, Status};
use crate::cnf::{Cnf, random_3sat};
use crate::sudoku;
use crate::walksat::WalkSat;

#[derive(Clone, Copy, PartialEq)]
pub enum Problem {
    Random3Sat { ratio: f64 },
    Sudoku { givens: usize },
}

pub const RANDOM_VARS: usize = 150;

#[derive(Clone)]
pub struct Params {
    pub problem: Problem,
    pub instance_seed: u64,
    pub solver_salt: u64,
}

pub fn instance(params: &Params) -> Cnf {
    match params.problem {
        Problem::Random3Sat { ratio } => {
            random_3sat(RANDOM_VARS, ratio, params.instance_seed)
        }
        Problem::Sudoku { givens } => {
            sudoku::encode(&sudoku::generate(params.instance_seed, givens))
        }
    }
}

pub struct Control {
    /// CDCL steps per second; 0 = paused, u32::MAX = unlimited.
    pub speed: AtomicU32,
    /// Pending single-step requests (consumed while paused).
    pub step_once: AtomicU32,
    /// Bumped whenever workers should rebuild from `params`.
    pub generation: AtomicU64,
    pub params: Mutex<Params>,
    /// CDCL's published cumulative work, tagged with its generation so
    /// the chaser never runs against a stale target: (gen & 0xFFFF) << 48
    /// | work. A single atomic keeps the pair consistent.
    pacer_work: AtomicU64,
}

fn pack_work(generation: u64, work: u64) -> u64 {
    (generation & 0xFFFF) << 48 | (work & 0xFFFF_FFFF_FFFF)
}

fn unpack_work(v: u64, generation: u64) -> Option<u64> {
    (v >> 48 == generation & 0xFFFF).then_some(v & 0xFFFF_FFFF_FFFF)
}

impl Control {
    pub fn new(params: Params) -> Arc<Self> {
        Arc::new(Control {
            speed: AtomicU32::new(20),
            step_once: AtomicU32::new(0),
            generation: AtomicU64::new(0),
            params: Mutex::new(params),
            pacer_work: AtomicU64::new(pack_work(0, 0)),
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PanelStatus {
    Running,
    Sat,
    Unsat,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Palette {
    /// `val`: -1 false, 0 unassigned, +1 true.
    Binary,
    /// `val`: 0 undecided, 1..=9 digit, -2 violated one-hot (no/multiple
    /// digits true).
    Digits,
}

/// One grid cell. `depth`: 0..1 shading channel (decision depth for
/// CDCL, flip recency for WalkSAT). `decision`: draw a ring.
#[derive(Clone, Copy)]
pub struct Cell {
    pub val: i16,
    pub depth: f32,
    pub decision: bool,
}

#[derive(Clone)]
pub struct PanelSnapshot {
    pub cells: Vec<Cell>,
    pub cols: usize,
    pub palette: Palette,
    pub stats: Vec<(&'static str, String)>,
    pub status: PanelStatus,
    pub headline: String,
    pub steps: u64,
}

impl PanelSnapshot {
    pub fn empty() -> Self {
        PanelSnapshot {
            cells: Vec::new(),
            cols: 15,
            palette: Palette::Binary,
            stats: Vec::new(),
            status: PanelStatus::Running,
            headline: String::new(),
            steps: 0,
        }
    }
}

pub fn format_count(n: u64) -> String {
    match n {
        0..=9_999 => n.to_string(),
        10_000..=999_999 => format!("{:.1}k", n as f64 / 1e3),
        _ => format!("{:.1}M", n as f64 / 1e6),
    }
}

/// A solver wrapped for the worker loop.
trait Runner {
    fn new(params: &Params, primary: &SeriesHandle, secondary: &SeriesHandle) -> Self;
    /// One observable step. Returns false once halted (SAT/UNSAT).
    fn step(&mut self) -> bool;
    /// Cumulative compute work (clause/literal touches).
    fn work(&self) -> u64;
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
        if !self.calls.is_multiple_of(self.stride) {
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
    problem: Problem,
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
            problem: params.problem,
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

    fn work(&self) -> u64 {
        self.solver.work
    }

    fn publish(&self, snap: &mut PanelSnapshot) {
        let s = &self.solver;
        let n = s.num_vars();
        let max_level = s.decision_level().max(1) as f32;
        snap.cells.clear();
        match self.problem {
            Problem::Random3Sat { .. } => {
                snap.cols = 15;
                snap.palette = Palette::Binary;
                for v in 0..n {
                    let (val, level, decision) = s.var_state(v);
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
            }
            Problem::Sudoku { .. } => {
                snap.cols = 9;
                snap.palette = Palette::Digits;
                for cell in 0..sudoku::CELLS {
                    let mut out = Cell { val: 0, depth: 0.0, decision: false };
                    for d in 0..9 {
                        let (val, level, decision) = s.var_state(cell * 9 + d);
                        if val == Some(true) {
                            out = Cell {
                                val: d as i16 + 1,
                                depth: level as f32 / max_level,
                                decision,
                            };
                            break;
                        }
                    }
                    snap.cells.push(out);
                }
            }
        }
        snap.status = match s.status {
            Status::Running => PanelStatus::Running,
            Status::Sat => PanelStatus::Sat,
            Status::Unsat => PanelStatus::Unsat,
        };
        snap.steps = self.steps;
        let props_per_decision = s.propagations as f64 / s.decisions.max(1) as f64;
        snap.stats = vec![
            ("decisions", format_count(s.decisions)),
            ("propagations", format_count(s.propagations)),
            ("props/decision", format!("{props_per_decision:.1}")),
            ("conflicts", format_count(s.conflicts)),
            ("learned", format_count(s.learned)),
            ("restarts", s.restarts.to_string()),
            ("trail", format!("{}/{}", s.trail_len(), n)),
            ("work", format_count(s.work)),
        ];
        snap.headline = match (s.status, self.finished_in) {
            (Status::Sat, Some(d)) => format!("satisfying assignment in {d:.1?}"),
            (Status::Unsat, Some(d)) => format!("proved unsatisfiable in {d:.1?}"),
            _ => self.headline.clone(),
        };
    }
}

// --- WalkSAT runner ---

struct WalkSatRunner {
    solver: WalkSat,
    problem: Problem,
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
            problem: params.problem,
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

    fn work(&self) -> u64 {
        self.solver.work
    }

    fn publish(&self, snap: &mut PanelSnapshot) {
        let s = &self.solver;
        let n = s.num_vars();
        // Flip-recency heat decaying over ~n/4 flips, so only the
        // currently-contested core glows.
        let heat_of = |v: usize| -> f32 {
            if s.last_flip[v] == 0 {
                return 0.0;
            }
            (-((s.flips - s.last_flip[v]) as f32) / (0.25 * n as f32)).exp()
        };
        snap.cells.clear();
        match self.problem {
            Problem::Random3Sat { .. } => {
                snap.cols = 15;
                snap.palette = Palette::Binary;
                for v in 0..n {
                    snap.cells.push(Cell {
                        val: if s.value(v) { 1 } else { -1 },
                        depth: heat_of(v),
                        decision: false,
                    });
                }
            }
            Problem::Sudoku { .. } => {
                snap.cols = 9;
                snap.palette = Palette::Digits;
                for cell in 0..sudoku::CELLS {
                    let mut digit = 0i16;
                    let mut trues = 0;
                    let mut heat = 0.0f32;
                    for d in 0..9 {
                        let v = cell * 9 + d;
                        heat = heat.max(heat_of(v));
                        if s.value(v) {
                            trues += 1;
                            digit = d as i16 + 1;
                        }
                    }
                    snap.cells.push(Cell {
                        val: if trues == 1 { digit } else { -2 },
                        depth: heat,
                        decision: false,
                    });
                }
            }
        }
        snap.status = if s.solved { PanelStatus::Sat } else { PanelStatus::Running };
        snap.steps = s.flips;
        snap.stats = vec![
            ("flips", format_count(s.flips)),
            ("unsat clauses", s.unsat_count().to_string()),
            ("best ever", s.best_unsat.to_string()),
            ("work", format_count(s.work)),
        ];
        snap.headline = match self.finished_in {
            Some(d) => format!("satisfying assignment in {d:.1?}"),
            None => "flipping — cannot prove UNSAT, only stumble on SAT".to_string(),
        };
    }
}

// --- worker loops ---

const TICK: Duration = Duration::from_millis(8);

/// Shared rebuild handling: returns a fresh runner when the generation
/// moved.
fn maybe_rebuild<R: Runner>(
    control: &Control,
    my_gen: &mut u64,
    runner: &mut Option<R>,
    primary: &SeriesHandle,
    secondary: &SeriesHandle,
) -> bool {
    let generation = control.generation.load(Relaxed);
    if generation != *my_gen || runner.is_none() {
        *my_gen = generation;
        let params = control.params.lock().unwrap().clone();
        *runner = Some(R::new(&params, primary, secondary));
        true
    } else {
        false
    }
}

/// The pacer (CDCL): speed-controlled in steps/s, publishes cumulative
/// work for the chaser.
fn pacer_worker<R: Runner>(
    control: Arc<Control>,
    shared: Arc<Mutex<PanelSnapshot>>,
    primary: SeriesHandle,
    secondary: SeriesHandle,
) {
    let mut my_gen = u64::MAX;
    let mut runner: Option<R> = None;
    let mut running = false;
    let mut carry = 0.0f64;

    loop {
        if maybe_rebuild(&control, &mut my_gen, &mut runner, &primary, &secondary) {
            running = true;
            carry = 0.0;
            control.pacer_work.store(pack_work(my_gen, 0), Relaxed);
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

        control.pacer_work.store(pack_work(my_gen, r.work()), Relaxed);
        r.publish(&mut shared.lock().unwrap());
    }
}

/// The chaser (WalkSAT): steps only while its cumulative work trails the
/// pacer's, so both solvers spend the same compute budget.
fn chaser_worker<R: Runner>(
    control: Arc<Control>,
    shared: Arc<Mutex<PanelSnapshot>>,
    primary: SeriesHandle,
    secondary: SeriesHandle,
) {
    let mut my_gen = u64::MAX;
    let mut runner: Option<R> = None;
    let mut running = false;

    loop {
        if maybe_rebuild(&control, &mut my_gen, &mut runner, &primary, &secondary) {
            running = true;
        }
        let r = runner.as_mut().unwrap();

        let mut stepped = 0u32;
        if running {
            // Only chase a target published for our generation; a stale
            // packed value (pacer mid-rebuild) reads as None.
            let target = unpack_work(control.pacer_work.load(Relaxed), my_gen);
            if let Some(target) = target {
                // Bounded batch keeps rebuilds and publishes responsive.
                while r.work() < target && stepped < 200_000 {
                    if !r.step() {
                        running = false;
                        break;
                    }
                    stepped += 1;
                }
            }
        }
        if stepped > 0 {
            r.publish(&mut shared.lock().unwrap());
        } else {
            r.publish(&mut shared.lock().unwrap());
            std::thread::sleep(TICK);
        }
    }
}

pub struct Panel {
    pub shared: Arc<Mutex<PanelSnapshot>>,
    pub primary: SeriesHandle,
    pub secondary: SeriesHandle,
}

fn panel() -> (Panel, Arc<Mutex<PanelSnapshot>>, SeriesHandle, SeriesHandle) {
    let shared = Arc::new(Mutex::new(PanelSnapshot::empty()));
    let primary = SeriesHandle::new(Vec::new());
    let secondary = SeriesHandle::new(Vec::new());
    (
        Panel {
            shared: shared.clone(),
            primary: primary.clone(),
            secondary: secondary.clone(),
        },
        shared,
        primary,
        secondary,
    )
}

pub fn spawn_cdcl(control: &Arc<Control>) -> Panel {
    let (p, shared, primary, secondary) = panel();
    let control = control.clone();
    std::thread::spawn(move || pacer_worker::<CdclRunner>(control, shared, primary, secondary));
    p
}

pub fn spawn_walksat(control: &Arc<Control>) -> Panel {
    let (p, shared, primary, secondary) = panel();
    let control = control.clone();
    std::thread::spawn(move || chaser_worker::<WalkSatRunner>(control, shared, primary, secondary));
    p
}
