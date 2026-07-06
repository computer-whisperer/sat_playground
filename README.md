# SAT playground

Two solvers race on the same instance, side by side, so you can watch
*structure exploitation* (CDCL) against *stochastic local search*
(WalkSAT — the mlx86-style loop, minus the temperature schedule).

![CDCL vs WalkSAT on a critical random 3-SAT instance](docs/random3sat.png)

Built with [damascene](https://crates.io/crates/damascene-core) for the UI
(retained-mode grids, live plots, headless SVG review render).

```
cargo run                    # the app (random 3-SAT)
cargo run -- --sudoku        # start on the sudoku problem
cargo run -- --race [seed]   # headless equal-work race on both problems
cargo run -- --review        # headless render + lint to out/ (no window)
cargo test                   # CDCL vs brute force, model/grid verification
```

## Fair pacing

The speed control paces **CDCL** in observable steps/s (one decision,
one watch-list propagation, one conflict, one backjump — so
single-stepping stays meaningful). WalkSAT is **locked to equal compute
work**: both solvers count clause/literal touches (watch-list scans,
analysis resolution, occurs-list scans for break counts and flip
updates), and the WalkSAT worker only flips while its cumulative count
trails CDCL's. This is the analog of comparing metaheuristics by trial
count, adapted to solvers whose cost lives in the inner loops rather
than a dominant fitness evaluation. The `work` stat on each panel shows
the running totals; when CDCL answers first, WalkSAT's budget freezes so
the panel shows exactly where equal compute left it.

## The two problem spaces

**Random 3-SAT** (n=150, seeded) — the *structureless* case. Ratio tabs
move across the phase transition: `easy` (3.0), `critical` (4.26),
`unsat` (5.2). On satisfiable critical instances WalkSAT genuinely wins
at equal work (~0.1–0.3x CDCL's budget) — uniform random instances have
nothing for clause learning to grip, and their well-spread solutions
are local search's home turf. On UNSAT instances CDCL terminates with a
proof; WalkSAT plateaus at best-ever 1–2 forever.

**Sudoku** (729 vars, ~12k clauses, one-hot encoding with redundant
per-unit at-least-one clauses) — the *structured* case, and the
reversal: CDCL solves 30-given puzzles with ~5 decisions and ~700
propagations (props/decision in the hundreds — nearly pure deduction,
watch the givens cascade fill the grid at level 0), while WalkSAT at
10x the work budget still has ~50 violated clauses. The givens tabs
(40/30/25) trade propagation depth for search.

![Sudoku: CDCL fills the grid by deduction while WalkSAT stays unsettled](docs/sudoku.png)

Left: CDCL's grid, filled by unit propagation off the givens (hundreds
of propagations, zero decisions). Right: WalkSAT at the same compute,
most cells still gray — no single digit has settled.

## What to watch

**CDCL (left).** Grid = current partial assignment (random: blue/red;
sudoku: digit hues), brightness = closeness to the root (level-0 =
proven facts), ring = decision. The plot is trail depth per step —
climbs are propagation cascades, cliffs are backjumps, red dots are
conflicts. Level-0 knowledge accumulating is the solver *provably
shrinking the search space* — something annealing can never do.

**WalkSAT (right).** A full assignment at all times; glow = recently
flipped, so the contested core stays visibly hot. Sudoku cells are gray
until exactly one digit variable is true — watch one-hot consistency
emerge (or fail to). The plot is the unsat-clause count: steep descent,
then the plateau.

Pause + **Step** advances CDCL one event (WalkSAT chases the work
delta automatically) — stepping through a propagation cascade is the
fastest way to internalize watched literals.

## Layout

- `src/cnf.rs` — literal encoding, random 3-SAT, xorshift RNG
- `src/cdcl.rs` — two-watched-literal propagation, 1UIP learning,
  VSIDS, backjumping, phase saving, Luby restarts; step-granular;
  work-instrumented
- `src/walksat.rs` — classic WalkSAT with break counts; work-instrumented
- `src/sudoku.rs` — puzzle generator + one-hot CNF encoding + decode
- `src/engine.rs` — pacer (CDCL) / chaser (WalkSAT) worker threads,
  work-parity lock, UI snapshots
- `src/main.rs` — damascene UI (grids, plots, controls)
- `src/tests.rs` — CDCL vs brute force; models verified; sudoku
  solutions decoded and validated
