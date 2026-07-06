//! SAT playground — watch CDCL exploit problem structure while WalkSAT
//! stumbles stochastically over the same random 3-SAT instance.
//!
//! Left panel: CDCL. Grid cells are variables — blue true, red false,
//! bright = assigned near the root (proven ground knowledge), dim =
//! deep speculative levels, ring = decision variable. The plot shows
//! trail depth per step: the sawtooth is the search breathing (climb =
//! propagation cascades, cliff = backjump/restart).
//!
//! Right panel: WalkSAT on the identical instance. Cells show the
//! current assignment with a warm glow on recently flipped variables —
//! thrashing regions stay hot. The plot is the unsat-clause count: the
//! classic noisy descent onto a plateau.

mod cdcl;
mod cnf;
mod engine;
mod sudoku;
#[cfg(test)]
mod tests;
mod walksat;

use std::sync::Arc;
use std::sync::atomic::Ordering::Relaxed;
use std::time::Duration;

use damascene_core::plot::{Decimation, LegendPosition, PlotSpec, Scale, line, scatter};
use damascene_core::prelude::*;
use damascene_winit_wgpu::HostConfig;

use engine::{Cell, Control, Palette, Panel, PanelSnapshot, PanelStatus, Params, Problem};

// Dark-surface palette (validated: lightness band, chroma, CVD ΔE, contrast).
const BLUE: [u8; 3] = [0x39, 0x87, 0xE5]; // variable = true
const RED: [u8; 3] = [0xE6, 0x67, 0x67]; // variable = false
const YELLOW: [u8; 3] = [0xC9, 0x85, 0x00]; // flip-recency heat
const AQUA: [u8; 3] = [0x19, 0x9E, 0x70]; // unsat-count line
const VIOLET: [u8; 3] = [0x90, 0x85, 0xE9]; // trail-depth line
const MUTED: [u8; 3] = [0x89, 0x87, 0x81]; // best-ever line
const CELL_DARK: [u8; 3] = [0x26, 0x26, 0x24]; // shading target / unassigned
const GRAY_CELL: [u8; 3] = [0x4A, 0x4A, 0x46]; // violated one-hot (sudoku)

/// Digit hues 1..=9 for the sudoku view.
const DIGITS: [[u8; 3]; 9] = [
    [0x39, 0x87, 0xE5], // 1 blue
    [0x19, 0x9E, 0x70], // 2 aqua
    [0xC9, 0x85, 0x00], // 3 yellow
    [0x90, 0x85, 0xE9], // 4 violet
    [0xE6, 0x67, 0x67], // 5 red
    [0xD5, 0x51, 0x81], // 6 magenta
    [0xD9, 0x59, 0x26], // 7 orange
    [0x00, 0x83, 0x00], // 8 green
    [0x58, 0xA0, 0xA8], // 9 teal
];

fn mix(a: [u8; 3], b: [u8; 3], t: f32) -> [u8; 3] {
    let t = t.clamp(0.0, 1.0);
    let ch = |x: u8, y: u8| (x as f32 + (y as f32 - x as f32) * t) as u8;
    [ch(a[0], b[0]), ch(a[1], b[1]), ch(a[2], b[2])]
}

fn rgb(c: [u8; 3]) -> Color {
    Color::srgb_u8(c[0], c[1], c[2])
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PanelKind {
    Cdcl,
    WalkSat,
}

struct SatApp {
    control: Arc<Control>,
    cdcl: Panel,
    walksat: Panel,
    // Per-frame snapshots, drained in before_build.
    cdcl_snap: PanelSnapshot,
    walksat_snap: PanelSnapshot,
    speed: String,
    problem: String,
    ratio: String,
    givens: String,
    seed: u64,
    instance_info: String,
}

impl SatApp {
    fn new() -> Self {
        let params = Params {
            problem: Problem::Random3Sat { ratio: 4.26 },
            instance_seed: 1,
            solver_salt: 1,
        };
        let instance_info = Self::describe(&params);
        let control = Control::new(params);
        let cdcl = engine::spawn_cdcl(&control);
        let walksat = engine::spawn_walksat(&control);
        SatApp {
            control,
            cdcl,
            walksat,
            cdcl_snap: PanelSnapshot::empty(),
            walksat_snap: PanelSnapshot::empty(),
            speed: "20".to_string(),
            problem: "random".to_string(),
            ratio: "4.26".to_string(),
            givens: "30".to_string(),
            seed: 1,
            instance_info,
        }
    }

    fn describe(params: &Params) -> String {
        let cnf = engine::instance(params);
        format!(
            "{} vars · {} clauses · seed {}",
            cnf.num_vars,
            cnf.clauses.len(),
            params.instance_seed
        )
    }

    fn cell_color(kind: PanelKind, palette: Palette, cell: &Cell) -> Color {
        let hue = match (palette, cell.val) {
            (Palette::Binary, 0) | (Palette::Digits, 0) => return rgb(CELL_DARK),
            (Palette::Binary, v) => {
                if v > 0 {
                    BLUE
                } else {
                    RED
                }
            }
            (Palette::Digits, -2) => GRAY_CELL, // violated one-hot
            (Palette::Digits, d) => DIGITS[(d - 1) as usize % 9],
        };
        match kind {
            // Root assignments bright, deep speculation dim.
            PanelKind::Cdcl => rgb(mix(hue, CELL_DARK, 0.15 + 0.62 * cell.depth)),
            PanelKind::WalkSat => {
                let base = mix(hue, CELL_DARK, 0.5);
                // Recently flipped cells glow: warm in the binary view,
                // toward white in the digit view (yellow is a digit hue).
                match palette {
                    Palette::Binary => rgb(mix(base, YELLOW, cell.depth * 0.85)),
                    Palette::Digits => rgb(mix(base, [0xE8, 0xE8, 0xE0], cell.depth * 0.6)),
                }
            }
        }
    }

    fn grid(kind: PanelKind, snap: &PanelSnapshot) -> El {
        let cols = snap.cols.max(1);
        let size = ((372.0 - 3.0 * (cols as f32 - 1.0)) / cols as f32).clamp(16.0, 36.0);
        let mut rows = Vec::new();
        for chunk in snap.cells.chunks(cols) {
            rows.push(
                row(chunk.iter().map(|cell| {
                    let el = El::new(Kind::Custom("cell"))
                        .width(Size::Fixed(size))
                        .height(Size::Fixed(size))
                        .fill(Self::cell_color(kind, snap.palette, cell))
                        .allow_lint(FindingKind::RawColor) // cell color is data
                        .radius(4.0);
                    if cell.decision {
                        el.stroke(Color::srgb_u8a(255, 255, 255, 170)).stroke_width(1.5)
                    } else {
                        el
                    }
                }))
                .gap(3.0),
            );
        }
        column(rows).gap(3.0)
    }

    fn status_badge(status: PanelStatus) -> El {
        match status {
            PanelStatus::Running => badge("solving").info(),
            PanelStatus::Sat => badge("SAT").success(),
            PanelStatus::Unsat => badge("UNSAT").destructive(),
        }
    }

    fn stats_row(stats: &[(&'static str, String)]) -> El {
        column(stats.chunks(6).map(|chunk| {
            row(chunk.iter().map(|(label, value)| {
                row([text(*label).caption().muted(), mono(value.clone()).small()])
                    .gap(tokens::SPACE_1)
            }))
            .gap(tokens::SPACE_4)
        }))
        .gap(tokens::SPACE_1)
    }

    fn panel(&self, kind: PanelKind) -> El {
        let (title, snap) = match kind {
            PanelKind::Cdcl => ("CDCL — deduction", &self.cdcl_snap),
            PanelKind::WalkSat => ("WalkSAT — stochastic local search", &self.walksat_snap),
        };
        let subtitle = match (kind, snap.palette) {
            (PanelKind::Cdcl, Palette::Binary) => {
                "blue true · red false · bright = near root · ring = decision"
            }
            (PanelKind::Cdcl, Palette::Digits) => {
                "hue = digit · bright = near root · ring = guessed cell"
            }
            (PanelKind::WalkSat, Palette::Binary) => {
                "locked to CDCL's compute · blue true · red false · warm glow = flipped"
            }
            (PanelKind::WalkSat, Palette::Digits) => {
                "locked to CDCL's compute · hue = settled digit · gray = unsettled · glow = flipped"
            }
        };

        let spec = match kind {
            PanelKind::Cdcl => PlotSpec::new()
                .x(Scale::linear())
                .y(Scale::linear())
                .add_mark(
                    line(&self.cdcl.primary)
                        .color(rgb(VIOLET))
                        .width(1.5)
                        .label("trail depth"),
                )
                .add_mark(
                    scatter(&self.cdcl.secondary)
                        .color(rgb(RED))
                        .size(5.0)
                        .label("conflicts"),
                )
                .downsample(Decimation::MinMax)
                .legend(LegendPosition::TopRight),
            PanelKind::WalkSat => PlotSpec::new()
                .x(Scale::linear())
                .y(Scale::linear())
                .add_mark(
                    line(&self.walksat.primary)
                        .color(rgb(AQUA))
                        .width(1.5)
                        .label("unsat clauses"),
                )
                .add_mark(
                    line(&self.walksat.secondary)
                        .color(rgb(MUTED))
                        .width(1.0)
                        .label("best ever"),
                )
                .downsample(Decimation::MinMax)
                .legend(LegendPosition::TopRight),
        };
        // Damascene persists a plot's pan/zoom view by node id, and X never
        // re-fits to growing data (follow-tail is future work in
        // PLOT2D_PLAN.md). While the solver is producing samples, vary the
        // key with the step counter so every frame re-seeds a fresh
        // auto-fit; once halted (or paused) the key goes stable and the
        // plot becomes zoomable/pannable.
        let base = match kind {
            PanelKind::Cdcl => "plot-cdcl",
            PanelKind::WalkSat => "plot-walksat",
        };
        let plot_key = if snap.status == PanelStatus::Running {
            format!("{base}@{}", snap.steps)
        } else {
            base.to_string()
        };

        // The chaser stalls at compute parity once the pacer has answered.
        let headline = if kind == PanelKind::WalkSat
            && snap.status == PanelStatus::Running
            && self.cdcl_snap.status != PanelStatus::Running
        {
            "work budget frozen — CDCL already answered with the same compute".to_string()
        } else {
            snap.headline.clone()
        };

        card([
            card_header([
                row([h3(title), spacer(), Self::status_badge(snap.status)]).align(Align::Center),
                text(subtitle).caption().muted(),
            ]),
            card_content([
                row([spacer(), Self::grid(kind, snap), spacer()]),
                Self::stats_row(&snap.stats),
                mono(headline).small().muted(),
                plot(spec).key(plot_key).height(Size::Fill(1.0)),
            ])
            .gap(tokens::SPACE_3)
            .height(Size::Fill(1.0)),
        ])
        .width(Size::Fill(1.0))
        .height(Size::Fill(1.0))
    }

    fn current_problem(&self) -> Problem {
        if self.problem == "sudoku" {
            Problem::Sudoku { givens: self.givens.parse().unwrap_or(30) }
        } else {
            Problem::Random3Sat { ratio: self.ratio.parse().unwrap_or(4.26) }
        }
    }

    fn reseed(&mut self, new_instance: bool) {
        let mut params = self.control.params.lock().unwrap();
        if new_instance {
            self.seed += 1;
            params.instance_seed = self.seed;
        }
        params.solver_salt += 1;
        params.problem = self.current_problem();
        let params_copy = params.clone();
        drop(params);
        self.instance_info = Self::describe(&params_copy);
        self.control.generation.fetch_add(1, Relaxed);
    }
}

impl App for SatApp {
    fn theme(&self) -> Theme {
        Theme::damascene_dark()
    }

    fn before_build(&mut self) {
        self.cdcl_snap = self.cdcl.shared.lock().unwrap().clone();
        self.walksat_snap = self.walksat.shared.lock().unwrap().clone();
    }

    fn build(&self, _cx: &BuildCx) -> El {
        let param_tabs = if self.problem == "sudoku" {
            vec![
                text("givens").caption().muted(),
                tabs_list(
                    "givens",
                    &self.givens,
                    [("40", "40"), ("30", "30"), ("25", "25")],
                ),
            ]
        } else {
            vec![
                text("ratio").caption().muted(),
                tabs_list(
                    "ratio",
                    &self.ratio,
                    [("3.0", "easy"), ("4.26", "critical"), ("5.2", "unsat")],
                ),
            ]
        };
        page([
            toolbar([
                toolbar_title("SAT playground"),
                text(self.instance_info.clone()).caption().muted(),
                spacer(),
                button("Step").key("step").secondary(),
                button("Rerun").key("rerun").secondary(),
                button("New instance").key("reseed").primary(),
            ])
            .gap(tokens::SPACE_3),
            row([
                text("problem").caption().muted(),
                tabs_list(
                    "problem",
                    &self.problem,
                    [("random", "random 3-SAT"), ("sudoku", "sudoku")],
                ),
            ]
            .into_iter()
            .chain(param_tabs)
            .chain([
                spacer(),
                text("CDCL steps/s").caption().muted(),
                tabs_list(
                    "speed",
                    &self.speed,
                    [("0", "0"), ("2", "2"), ("20", "20"), ("500", "500"), ("max", "∞")],
                ),
            ])
            .collect::<Vec<_>>())
            .gap(tokens::SPACE_3)
            .align(Align::Center),
            row([self.panel(PanelKind::Cdcl), self.panel(PanelKind::WalkSat)])
                .gap(tokens::SPACE_4)
                .height(Size::Fill(1.0)),
        ])
        .gap(tokens::SPACE_3)
    }

    fn on_event(&mut self, event: UiEvent, _cx: &EventCx) {
        if tabs::apply_event(&mut self.speed, &event, "speed", |s| Some(s.to_string())) {
            let speed = match self.speed.as_str() {
                "max" => u32::MAX,
                s => s.parse().unwrap_or(20),
            };
            self.control.speed.store(speed, Relaxed);
        } else if tabs::apply_event(&mut self.ratio, &event, "ratio", |s| Some(s.to_string()))
            || tabs::apply_event(&mut self.givens, &event, "givens", |s| Some(s.to_string()))
            || tabs::apply_event(&mut self.problem, &event, "problem", |s| Some(s.to_string()))
        {
            self.reseed(true);
        } else if event.is_click_or_activate("step") {
            self.control.speed.store(0, Relaxed);
            self.speed = "0".to_string();
            self.control.step_once.fetch_add(1, Relaxed);
        } else if event.is_click_or_activate("rerun") {
            self.reseed(false);
        } else if event.is_click_or_activate("reseed") {
            self.reseed(true);
        }
    }
}

fn new_app() -> SatApp {
    let mut app = SatApp::new();
    if std::env::args().any(|a| a == "--sudoku") {
        app.problem = "sudoku".to_string();
        app.reseed(false);
    }
    app
}

/// `--review`: headless render to out/review.{svg,lint.txt,…} — the
/// damascene no-window review loop.
fn review() -> Result<(), Box<dyn std::error::Error>> {
    let mut app = new_app();
    // Let the workers run a while so the plots carry real trajectories — a
    // representative frame, not the empty first tick.
    std::thread::sleep(Duration::from_millis(2500));
    app.before_build();
    let theme = app.theme();
    let viewport = Rect::new(0.0, 0.0, 1560.0, 960.0);
    let mut root = app.build(&BuildCx::new(&theme).with_viewport(viewport.w, viewport.h));
    let bundle = damascene_core::render_bundle_themed(&mut root, viewport, &theme);
    let out = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("out");
    for p in damascene_core::write_bundle(&bundle, &out, "review")? {
        println!("wrote {}", p.display());
    }
    if bundle.lint.findings.is_empty() {
        println!("lint: clean");
        Ok(())
    } else {
        eprint!("lint findings ({}):\n{}", bundle.lint.findings.len(), bundle.lint.text());
        std::process::exit(1);
    }
}

/// `--race [seed]`: run both solvers headless at equal compute work
/// (clause/literal touches) and print the verdict — the numbers behind
/// the UI race, without the pacing.
fn race(problem: Problem, seed: u64) {
    let params = Params { problem, instance_seed: seed, solver_salt: seed };
    let cnf = engine::instance(&params);
    let name = match problem {
        Problem::Random3Sat { ratio } => format!("random 3-SAT r={ratio}"),
        Problem::Sudoku { givens } => format!("sudoku givens={givens}"),
    };

    let mut cdcl = cdcl::Cdcl::new(&cnf, seed);
    let mut steps = 0u64;
    while cdcl.status == cdcl::Status::Running && steps < 50_000_000 {
        cdcl.step();
        steps += 1;
    }
    let budget = cdcl.work;
    println!(
        "{name} seed {seed}: CDCL {:?} · work {} ({} decisions, {} propagations, {} conflicts, {} restarts)",
        cdcl.status,
        engine::format_count(budget),
        cdcl.decisions,
        cdcl.propagations,
        cdcl.conflicts,
        cdcl.restarts,
    );

    let mut walk = walksat::WalkSat::new(&cnf, seed);
    let mut at_budget: Option<usize> = None;
    // Give WalkSAT 10x CDCL's budget, noting where it stood at parity.
    while walk.work < budget.saturating_mul(10) {
        if at_budget.is_none() && walk.work >= budget {
            at_budget = Some(walk.unsat_count());
        }
        if !walk.step() {
            break;
        }
    }
    let verdict = if walk.solved {
        let ratio = walk.work as f64 / budget.max(1) as f64;
        format!("SAT · work {} ({ratio:.2}x CDCL)", engine::format_count(walk.work))
    } else {
        format!("unsolved at 10x CDCL's work (best {})", walk.best_unsat)
    };
    let parity = match at_budget {
        Some(u) => format!(" · {u} unsat at CDCL's budget"),
        None => String::new(),
    };
    println!("{name} seed {seed}: WalkSAT {verdict} · {} flips{parity}", walk.flips);
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    if std::env::args().any(|a| a == "--review") {
        return review();
    }
    if std::env::args().any(|a| a == "--race") {
        let seed = std::env::args().next_back().and_then(|s| s.parse().ok()).unwrap_or(1);
        race(Problem::Random3Sat { ratio: 4.26 }, seed);
        race(Problem::Sudoku { givens: 30 }, seed);
        return Ok(());
    }
    let viewport = Rect::new(0.0, 0.0, 1560.0, 960.0);
    let config = HostConfig::default().with_redraw_interval(Duration::from_millis(33));
    damascene_winit_wgpu::run_with_config("SAT playground", viewport, new_app(), config)
}
