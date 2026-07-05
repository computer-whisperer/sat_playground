//! Solver correctness: CDCL cross-checked against brute force on small
//! instances across the ratio sweep; WalkSAT solutions verified.

use crate::cdcl::{Cdcl, Status};
use crate::cnf::{Cnf, random_3sat};
use crate::sudoku;
use crate::walksat::WalkSat;

fn brute_force_sat(cnf: &Cnf) -> bool {
    assert!(cnf.num_vars <= 20);
    (0u32..1 << cnf.num_vars).any(|bits| {
        cnf.clauses
            .iter()
            .all(|c| c.iter().any(|l| l.eval(bits >> l.var() & 1 == 1)))
    })
}

fn run_cdcl(cnf: &Cnf, seed: u64) -> Status {
    let mut solver = Cdcl::new(cnf, seed);
    for _ in 0..2_000_000 {
        solver.step();
        if solver.status != Status::Running {
            break;
        }
    }
    solver.status
}

#[test]
fn cdcl_matches_brute_force() {
    for seed in 0..60 {
        for &ratio in &[3.0, 4.26, 5.2, 6.5] {
            let cnf = random_3sat(12, ratio, seed);
            let expected = brute_force_sat(&cnf);
            let got = run_cdcl(&cnf, seed);
            let want = if expected { Status::Sat } else { Status::Unsat };
            assert_eq!(got, want, "seed {seed} ratio {ratio}");
        }
    }
}

#[test]
fn cdcl_sat_assignment_is_valid() {
    // On larger instances, check the model CDCL reports actually satisfies.
    for seed in 0..10 {
        let cnf = random_3sat(120, 4.0, seed);
        let mut solver = Cdcl::new(&cnf, seed);
        for _ in 0..20_000_000 {
            solver.step();
            if solver.status != Status::Running {
                break;
            }
        }
        assert_ne!(solver.status, Status::Running, "seed {seed} did not terminate");
        if solver.status == Status::Sat {
            for clause in &cnf.clauses {
                assert!(
                    clause
                        .iter()
                        .any(|l| l.eval(solver.var_state(l.var()).0.unwrap())),
                    "unsatisfied clause under reported model, seed {seed}"
                );
            }
        }
    }
}

#[test]
fn cdcl_terminates_at_ui_scale() {
    // The exact instances the UI runs: n=150 at the phase transition.
    for seed in 1..4 {
        let cnf = random_3sat(150, 4.26, seed);
        assert_ne!(
            run_cdcl(&cnf, seed),
            Status::Running,
            "seed {seed} did not terminate within the step budget"
        );
    }
}

#[test]
fn sudoku_encoding_solves_to_valid_grids() {
    for seed in 0..5 {
        for &givens in &[40, 30, 25] {
            let puzzle = sudoku::generate(seed, givens);
            let cnf = sudoku::encode(&puzzle);
            let mut solver = Cdcl::new(&cnf, seed);
            let mut steps = 0u64;
            while solver.status == Status::Running && steps < 20_000_000 {
                solver.step();
                steps += 1;
            }
            assert_eq!(solver.status, Status::Sat, "seed {seed} givens {givens}");
            let grid = sudoku::decode(|v| solver.var_state(v).0);
            assert!(
                sudoku::valid_solution(&grid, &puzzle),
                "invalid solution, seed {seed} givens {givens}"
            );
        }
    }
}

#[test]
fn work_counters_advance() {
    let cnf = random_3sat(100, 4.0, 7);
    let mut cdcl = Cdcl::new(&cnf, 7);
    let mut walk = WalkSat::new(&cnf, 7);
    for _ in 0..1000 {
        cdcl.step();
        walk.step();
    }
    assert!(cdcl.work > 1000, "CDCL work counter barely moved: {}", cdcl.work);
    assert!(walk.work > 1000, "WalkSAT work counter barely moved: {}", walk.work);
}

#[test]
fn walksat_solutions_are_valid() {
    let mut solved = 0;
    for seed in 0..10 {
        let cnf = random_3sat(80, 3.5, seed); // under-constrained: easy for local search
        let mut solver = WalkSat::new(&cnf, seed);
        for _ in 0..2_000_000 {
            if !solver.step() {
                break;
            }
        }
        if solver.solved {
            solved += 1;
            for clause in &cnf.clauses {
                assert!(
                    clause.iter().any(|l| l.eval(solver.value(l.var()))),
                    "WalkSAT claimed SAT but clause unsatisfied, seed {seed}"
                );
            }
            assert_eq!(solver.unsat_count(), 0);
        }
    }
    assert!(solved >= 8, "WalkSAT solved only {solved}/10 easy instances");
}
