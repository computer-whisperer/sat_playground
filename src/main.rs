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
#[cfg(test)]
mod tests;
mod walksat;

use std::sync::Arc;
use std::sync::atomic::Ordering::Relaxed;
use std::time::Duration;

use damascene_core::plot::{Decimation, LegendPosition, PlotSpec, Scale, line, scatter};
use damascene_core::prelude::*;
use damascene_winit_wgpu::HostConfig;

use engine::{Cell, Control, Panel, PanelSnapshot, PanelStatus, Params};

const NUM_VARS: usize = 150;
const GRID_COLS: usize = 15;

// Dark-surface palette (validated: lightness band, chroma, CVD ΔE, contrast).
const BLUE: [u8; 3] = [0x39, 0x87, 0xE5]; // variable = true
const RED: [u8; 3] = [0xE6, 0x67, 0x67]; // variable = false
const YELLOW: [u8; 3] = [0xC9, 0x85, 0x00]; // flip-recency heat
const AQUA: [u8; 3] = [0x19, 0x9E, 0x70]; // unsat-count line
const VIOLET: [u8; 3] = [0x90, 0x85, 0xE9]; // trail-depth line
const MUTED: [u8; 3] = [0x89, 0x87, 0x81]; // best-ever line
const CELL_DARK: [u8; 3] = [0x26, 0x26, 0x24]; // shading target / unassigned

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
    ratio: String,
    seed: u64,
}

impl SatApp {
    fn new() -> Self {
        let params = Params {
            num_vars: NUM_VARS,
            ratio: 4.26,
            instance_seed: 1,
            solver_salt: 1,
        };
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
            ratio: "4.26".to_string(),
            seed: 1,
        }
    }

    fn cell_color(kind: PanelKind, cell: &Cell) -> Color {
        match kind {
            PanelKind::Cdcl => match cell.val {
                0 => rgb(CELL_DARK),
                v => {
                    let hue = if v > 0 { BLUE } else { RED };
                    // Root assignments bright, deep speculation dim.
                    rgb(mix(hue, CELL_DARK, 0.15 + 0.62 * cell.depth))
                }
            },
            PanelKind::WalkSat => {
                let hue = if cell.val > 0 { BLUE } else { RED };
                let base = mix(hue, CELL_DARK, 0.55);
                // Recently flipped variables glow warm.
                rgb(mix(base, YELLOW, cell.depth * 0.85))
            }
        }
    }

    fn grid(kind: PanelKind, cells: &[Cell]) -> El {
        let mut rows = Vec::new();
        for chunk in cells.chunks(GRID_COLS) {
            rows.push(
                row(chunk.iter().map(|cell| {
                    let el = El::new(Kind::Custom("cell"))
                        .width(Size::Fixed(22.0))
                        .height(Size::Fixed(22.0))
                        .fill(Self::cell_color(kind, cell))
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
        row(stats.iter().map(|(label, value)| {
            row([text(*label).caption().muted(), mono(value.clone()).small()]).gap(tokens::SPACE_1)
        }))
        .gap(tokens::SPACE_4)
    }

    fn panel(&self, kind: PanelKind) -> El {
        let (title, subtitle, snap) = match kind {
            PanelKind::Cdcl => (
                "CDCL — deduction",
                "blue true · red false · bright = near root · ring = decision",
                &self.cdcl_snap,
            ),
            PanelKind::WalkSat => (
                "WalkSAT — stochastic local search",
                "blue true · red false · warm glow = recently flipped",
                &self.walksat_snap,
            ),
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

        card([
            card_header([
                row([h3(title), spacer(), Self::status_badge(snap.status)]).align(Align::Center),
                text(subtitle).caption().muted(),
            ]),
            card_content([
                row([spacer(), Self::grid(kind, &snap.cells), spacer()]),
                Self::stats_row(&snap.stats),
                mono(snap.headline.clone()).small().muted(),
                plot(spec).key(plot_key).height(Size::Fill(1.0)),
            ])
            .gap(tokens::SPACE_3)
            .height(Size::Fill(1.0)),
        ])
        .width(Size::Fill(1.0))
        .height(Size::Fill(1.0))
    }

    fn reseed(&mut self, new_instance: bool) {
        let mut params = self.control.params.lock().unwrap();
        if new_instance {
            self.seed += 1;
            params.instance_seed = self.seed;
        }
        params.solver_salt += 1;
        params.ratio = self.ratio.parse().unwrap_or(4.26);
        drop(params);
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
        let num_clauses = (NUM_VARS as f64 * self.ratio.parse().unwrap_or(4.26)).round() as usize;
        page([
            toolbar([
                toolbar_title("SAT playground"),
                text(format!("{NUM_VARS} vars · {num_clauses} clauses · seed {}", self.seed))
                    .caption()
                    .muted(),
                spacer(),
                button("Step").key("step").secondary(),
                button("Rerun").key("rerun").secondary(),
                button("New instance").key("reseed").primary(),
            ])
            .gap(tokens::SPACE_3),
            row([
                text("ratio").caption().muted(),
                tabs_list(
                    "ratio",
                    &self.ratio,
                    [("3.0", "easy"), ("4.26", "critical"), ("5.2", "unsat")],
                ),
                spacer(),
                text("steps/s").caption().muted(),
                tabs_list(
                    "speed",
                    &self.speed,
                    [("0", "0"), ("2", "2"), ("20", "20"), ("500", "500"), ("max", "∞")],
                ),
            ])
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
        } else if tabs::apply_event(&mut self.ratio, &event, "ratio", |s| Some(s.to_string())) {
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

/// `--review`: headless render to out/review.{svg,lint.txt,…} — the
/// damascene no-window review loop.
fn review() -> Result<(), Box<dyn std::error::Error>> {
    let mut app = SatApp::new();
    std::thread::sleep(Duration::from_millis(600)); // let the workers publish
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

/// `--race [seed]`: run both solvers headless to completion and print
/// step counts — the numbers behind the UI race, without the pacing.
fn race(seed: u64) {
    let cnf = cnf::random_3sat(NUM_VARS, 4.26, seed);
    let mut cdcl = cdcl::Cdcl::new(&cnf, seed);
    let mut steps = 0u64;
    while cdcl.status == cdcl::Status::Running && steps < 50_000_000 {
        cdcl.step();
        steps += 1;
    }
    println!(
        "seed {seed}: CDCL {:?} in {steps} steps ({} decisions, {} propagations, {} conflicts, {} learned, {} restarts)",
        cdcl.status, cdcl.decisions, cdcl.propagations, cdcl.conflicts, cdcl.learned, cdcl.restarts
    );
    let mut walk = walksat::WalkSat::new(&cnf, seed);
    let mut flips = 0u64;
    while flips < 50_000_000 && walk.step() {
        flips += 1;
    }
    println!(
        "seed {seed}: WalkSAT {} in {flips} flips",
        if walk.solved { "SAT" } else { "gave up" }
    );
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    if std::env::args().any(|a| a == "--review") {
        return review();
    }
    if std::env::args().any(|a| a == "--race") {
        let seed = std::env::args().last().and_then(|s| s.parse().ok()).unwrap_or(1);
        race(seed);
        return Ok(());
    }
    let viewport = Rect::new(0.0, 0.0, 1560.0, 960.0);
    let config = HostConfig::default().with_redraw_interval(Duration::from_millis(33));
    damascene_winit_wgpu::run_with_config("SAT playground", viewport, SatApp::new(), config)
}
