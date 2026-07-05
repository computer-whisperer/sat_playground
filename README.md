# SAT playground

Two solvers race on the same random 3-SAT instance, side by side, so you
can watch *structure exploitation* (CDCL) against *stochastic local
search* (WalkSAT — the mlx86-style loop, minus the temperature schedule).

```
cargo run              # the app
cargo run -- --review  # headless render + lint to out/ (no window)
cargo test             # CDCL vs brute force, model verification
```

## What to watch

**CDCL (left).** The grid is the partial assignment: blue true, red
false, brightness = closeness to the root (level-0 assignments are
permanent proven facts), white ring = decision variable. Everything else
on the trail was *deduced* by unit propagation. The plot is trail depth
per step — a sawtooth where climbs are propagation cascades and cliffs
are conflict-driven backjumps. `props/decision` is the leverage number:
how many assignments each guess buys for free. Watch level-0 knowledge
accumulate as learned clauses pin variables permanently — that is the
solver *provably shrinking the search space*, something annealing can
never do.

**WalkSAT (right).** A full assignment at all times, warm glow = flipped
recently. The plot is the unsat-clause count: steep descent, then a
noisy plateau where the glowing cells show the contested core it keeps
thrashing. On an UNSAT instance it walks forever — it can stumble onto a
model but can never prove absence.

**The ratio tabs** move the instance across the phase transition:
- `easy` (m/n = 3.0) — under-constrained, both solvers win instantly;
- `critical` (4.26) — the hard region, where the contrast is starkest;
- `unsat` (5.2) — over-constrained: CDCL proves UNSAT, WalkSAT plateaus
  forever.

Pause + **Step** walks CDCL one event at a time (one decision, one
literal's watch-list propagation, one conflict, one backjump) — stepping
through a propagation cascade is the fastest way to internalize watched
literals.

## Layout

- `src/cnf.rs` — instance generation, literal encoding, xorshift RNG
- `src/cdcl.rs` — two-watched-literal propagation, 1UIP learning,
  VSIDS, backjumping, phase saving, Luby restarts; step-granular
- `src/walksat.rs` — classic WalkSAT with break counts
- `src/engine.rs` — solver worker threads, pacing, UI snapshots
- `src/main.rs` — damascene UI (grids, plots, controls)
- `src/tests.rs` — CDCL cross-checked against brute force; all reported
  models verified against the formula
