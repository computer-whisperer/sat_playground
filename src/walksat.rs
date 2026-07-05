//! Classic WalkSAT: stochastic local search over complete assignments.
//!
//! The direct analog of a simulated-annealing loop — no deduction, no
//! memory of why a state failed. Each step picks a random unsatisfied
//! clause and flips one of its variables: a zero-break "freebie" if one
//! exists, otherwise a random walk with probability `noise`, otherwise
//! the greedy minimum-break flip. It can never prove UNSAT — on an
//! unsatisfiable instance it walks forever.

use crate::cnf::{Cnf, Lit, Rng};

pub struct WalkSat {
    num_vars: usize,
    clauses: Vec<Vec<Lit>>,
    /// occurs[l.idx()] = clauses containing literal l.
    occurs: Vec<Vec<usize>>,
    assign: Vec<bool>,
    /// Number of currently-true literals per clause.
    n_true: Vec<u32>,
    /// Unsatisfied clause indices, with positions for O(1) removal.
    unsat: Vec<usize>,
    unsat_pos: Vec<usize>,
    rng: Rng,
    noise: f64,

    pub flips: u64,
    pub best_unsat: usize,
    pub flip_count: Vec<u32>,
    pub last_flip: Vec<u64>,
    pub solved: bool,
    /// Compute-work proxy in clause touches: every occurs-list entry
    /// examined for a break count or updated by a flip counts one — the
    /// same currency as CDCL's watch/analysis touches.
    pub work: u64,
}

const NOT_IN_UNSAT: usize = usize::MAX;

impl WalkSat {
    pub fn new(cnf: &Cnf, seed: u64) -> Self {
        let n = cnf.num_vars;
        let m = cnf.clauses.len();
        let mut rng = Rng::new(seed ^ 0xDA7A_5EED);
        let mut occurs = vec![Vec::new(); 2 * n];
        for (ci, lits) in cnf.clauses.iter().enumerate() {
            for &l in lits {
                occurs[l.idx()].push(ci);
            }
        }
        let assign: Vec<bool> = (0..n).map(|_| rng.bool()).collect();
        let mut s = WalkSat {
            num_vars: n,
            clauses: cnf.clauses.clone(),
            occurs,
            assign,
            n_true: vec![0; m],
            unsat: Vec::new(),
            unsat_pos: vec![NOT_IN_UNSAT; m],
            rng,
            noise: 0.5,
            flips: 0,
            best_unsat: m,
            flip_count: vec![0; n],
            last_flip: vec![0; n],
            solved: false,
            work: 0,
        };
        for ci in 0..m {
            s.n_true[ci] = s.clauses[ci]
                .iter()
                .filter(|&&l| l.eval(s.assign[l.var()]))
                .count() as u32;
            if s.n_true[ci] == 0 {
                s.unsat_pos[ci] = s.unsat.len();
                s.unsat.push(ci);
            }
        }
        s.best_unsat = s.unsat.len();
        s
    }

    /// The literal of `v` that is true under the current assignment.
    fn true_lit(&self, v: usize) -> Lit {
        Lit::new(v, !self.assign[v])
    }

    /// Break count: satisfied clauses that flipping `v` would break —
    /// exactly those where v's true literal is the sole satisfier.
    fn break_count(&mut self, v: usize) -> usize {
        let occ = &self.occurs[self.true_lit(v).idx()];
        self.work += occ.len() as u64;
        occ.iter().filter(|&&ci| self.n_true[ci] == 1).count()
    }

    fn flip(&mut self, v: usize) {
        self.work += (self.occurs[self.true_lit(v).idx()].len()
            + self.occurs[self.true_lit(v).negate().idx()].len()) as u64;
        // The old true literal goes false...
        for i in 0..self.occurs[self.true_lit(v).idx()].len() {
            let ci = self.occurs[self.true_lit(v).idx()][i];
            self.n_true[ci] -= 1;
            if self.n_true[ci] == 0 {
                self.unsat_pos[ci] = self.unsat.len();
                self.unsat.push(ci);
            }
        }
        self.assign[v] = !self.assign[v];
        // ...and the new true literal satisfies its clauses.
        for i in 0..self.occurs[self.true_lit(v).idx()].len() {
            let ci = self.occurs[self.true_lit(v).idx()][i];
            self.n_true[ci] += 1;
            if self.n_true[ci] == 1 {
                let pos = self.unsat_pos[ci];
                let last = *self.unsat.last().unwrap();
                self.unsat.swap_remove(pos);
                if pos < self.unsat.len() {
                    self.unsat_pos[last] = pos;
                }
                self.unsat_pos[ci] = NOT_IN_UNSAT;
            }
        }
        self.flips += 1;
        self.flip_count[v] += 1;
        self.last_flip[v] = self.flips;
    }

    /// One flip. Returns false once a satisfying assignment is reached.
    pub fn step(&mut self) -> bool {
        if self.unsat.is_empty() {
            self.solved = true;
            return false;
        }
        let clause = self.unsat[self.rng.below(self.unsat.len())];
        let lits = self.clauses[clause].clone();

        let breaks: Vec<usize> = lits.iter().map(|l| self.break_count(l.var())).collect();
        let min_break = *breaks.iter().min().unwrap();
        let v = if min_break == 0 {
            // Freebie: a flip that breaks nothing.
            let free: Vec<usize> = (0..lits.len()).filter(|&i| breaks[i] == 0).collect();
            lits[free[self.rng.below(free.len())]].var()
        } else if self.rng.chance(self.noise) {
            lits[self.rng.below(lits.len())].var()
        } else {
            let mut best = 0;
            for i in 1..lits.len() {
                if breaks[i] < breaks[best] {
                    best = i;
                }
            }
            lits[best].var()
        };
        self.flip(v);
        self.best_unsat = self.best_unsat.min(self.unsat.len());
        true
    }

    pub fn unsat_count(&self) -> usize {
        self.unsat.len()
    }
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }
    pub fn value(&self, v: usize) -> bool {
        self.assign[v]
    }
}
