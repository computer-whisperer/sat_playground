//! A readable CDCL solver: two-watched-literal unit propagation, 1UIP
//! conflict analysis with clause learning, VSIDS variable activity,
//! non-chronological backjumping, phase saving, and Luby restarts.
//!
//! Written for step-at-a-time observation, not throughput: `step()`
//! advances the solver by exactly one observable event (one decision, the
//! propagation of one trail entry, one conflict, one backjump, one
//! restart) so a UI can single-step through a propagation cascade.
//!
//! Deliberately omitted at toy scale: learned-clause deletion, clause
//! minimization, watched-literal blockers.

use crate::cnf::{Cnf, Lit, Rng};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    Running,
    Sat,
    Unsat,
}

/// What a single `step()` did — one line of narration per event.
#[derive(Clone, Copy, Debug)]
pub enum Event {
    Decide(Lit),
    /// Processed one trail entry's watch list, implying `implied` new
    /// literals (0 is common: the watches all found other homes).
    Propagate { implied: u32 },
    Conflict,
    Backjump { from: u32, to: u32, learned_len: usize },
    Restart,
    Sat,
    Unsat,
}

struct Clause {
    /// `lits[0]` and `lits[1]` are the watched literals. For a clause
    /// that is currently the reason for an implication, `lits[0]` is the
    /// implied literal (propagation never disturbs a satisfied watch).
    lits: Vec<Lit>,
    learned: bool,
}

pub struct Cdcl {
    num_vars: usize,
    clauses: Vec<Clause>,
    /// watches[l.idx()] = clauses currently watching literal l.
    watches: Vec<Vec<usize>>,

    assign: Vec<Option<bool>>,
    level: Vec<u32>,
    reason: Vec<Option<usize>>,
    is_decision: Vec<bool>,
    saved_phase: Vec<bool>,

    trail: Vec<Lit>,
    /// trail_lim[d] = trail length when decision level d+1 was opened.
    trail_lim: Vec<usize>,
    /// First trail entry not yet propagated.
    qhead: usize,

    /// VSIDS: bump on conflict participation, geometric decay.
    activity: Vec<f64>,
    var_inc: f64,

    /// Conflict found by propagation, waiting for analysis next step.
    pending_conflict: Option<usize>,
    conflicts_since_restart: u64,
    restart_count: u64,

    seen: Vec<bool>, // scratch for analyze()

    pub status: Status,
    pub decisions: u64,
    pub propagations: u64,
    pub conflicts: u64,
    pub learned: u64,
    pub restarts: u64,
    /// Compute-work proxy in clause/literal touches: every watcher clause
    /// examined, replacement literal scanned, analysis literal resolved,
    /// trail entry popped, and decision candidate scanned counts one. The
    /// common currency for fair pacing against WalkSAT's occurs-list scans.
    pub work: u64,
}

impl Cdcl {
    pub fn new(cnf: &Cnf, seed: u64) -> Self {
        let n = cnf.num_vars;
        let mut rng = Rng::new(seed);
        let mut s = Cdcl {
            num_vars: n,
            clauses: Vec::with_capacity(cnf.clauses.len() * 2),
            watches: vec![Vec::new(); 2 * n],
            assign: vec![None; n],
            level: vec![0; n],
            reason: vec![None; n],
            is_decision: vec![false; n],
            saved_phase: (0..n).map(|_| rng.bool()).collect(),
            trail: Vec::with_capacity(n),
            trail_lim: Vec::new(),
            qhead: 0,
            activity: vec![0.0; n],
            var_inc: 1.0,
            pending_conflict: None,
            conflicts_since_restart: 0,
            restart_count: 0,
            seen: vec![false; n],
            status: Status::Running,
            decisions: 0,
            propagations: 0,
            conflicts: 0,
            learned: 0,
            restarts: 0,
            work: 0,
        };
        for lits in &cnf.clauses {
            let ci = s.add_clause(lits.clone(), false);
            // Unit input clauses (e.g. puzzle givens) assign at level 0.
            if lits.len() == 1 {
                match s.value(lits[0]) {
                    None => s.enqueue(lits[0], Some(ci)),
                    Some(false) => s.status = Status::Unsat,
                    Some(true) => {}
                }
            }
        }
        s
    }

    fn add_clause(&mut self, lits: Vec<Lit>, learned: bool) -> usize {
        let ci = self.clauses.len();
        if lits.len() >= 2 {
            self.watches[lits[0].idx()].push(ci);
            self.watches[lits[1].idx()].push(ci);
        }
        self.clauses.push(Clause { lits, learned });
        ci
    }

    fn value(&self, l: Lit) -> Option<bool> {
        self.assign[l.var()].map(|v| l.eval(v))
    }

    fn current_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    fn enqueue(&mut self, l: Lit, reason: Option<usize>) {
        debug_assert!(self.assign[l.var()].is_none());
        let v = l.var();
        self.assign[v] = Some(!l.is_neg());
        self.saved_phase[v] = !l.is_neg();
        self.level[v] = self.current_level();
        self.reason[v] = reason;
        self.is_decision[v] = reason.is_none() && self.current_level() > 0;
        self.trail.push(l);
    }

    fn backtrack(&mut self, to_level: u32) {
        let keep = self.trail_lim[to_level as usize];
        self.work += (self.trail.len() - keep) as u64;
        for &l in &self.trail[keep..] {
            let v = l.var();
            self.assign[v] = None;
            self.reason[v] = None;
            self.is_decision[v] = false;
        }
        self.trail.truncate(keep);
        self.trail_lim.truncate(to_level as usize);
        self.qhead = self.trail.len();
    }

    fn bump(&mut self, var: usize) {
        self.activity[var] += self.var_inc;
        if self.activity[var] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
    }

    /// Process the watch list of one trail entry. Returns the number of
    /// newly implied literals, or sets `pending_conflict`.
    fn propagate_one(&mut self) -> u32 {
        let p = self.trail[self.qhead];
        self.qhead += 1;
        let false_lit = p.negate();

        let mut ws = std::mem::take(&mut self.watches[false_lit.idx()]);
        let mut implied = 0u32;
        let mut i = 0;
        while i < ws.len() {
            let ci = ws[i];
            self.work += 1;
            // Normalize so the falsified watch sits at lits[1].
            if self.clauses[ci].lits[0] == false_lit {
                self.clauses[ci].lits.swap(0, 1);
            }
            let other = self.clauses[ci].lits[0];
            if self.value(other) == Some(true) {
                i += 1; // clause already satisfied through its other watch
                continue;
            }
            // Try to move the watch to a non-false literal.
            let replacement = (2..self.clauses[ci].lits.len()).find(|&k| {
                self.work += 1;
                self.value(self.clauses[ci].lits[k]) != Some(false)
            });
            if let Some(k) = replacement {
                self.clauses[ci].lits.swap(1, k);
                let w = self.clauses[ci].lits[1];
                self.watches[w.idx()].push(ci);
                ws.swap_remove(i); // this clause no longer watches false_lit
                continue;
            }
            // Every other literal is false: unit under `other`, or conflict.
            if self.value(other) == Some(false) {
                self.pending_conflict = Some(ci);
                self.watches[false_lit.idx()] = ws;
                return implied;
            }
            self.enqueue(other, Some(ci));
            self.propagations += 1;
            implied += 1;
            i += 1;
        }
        self.watches[false_lit.idx()] = ws;
        implied
    }

    /// 1UIP conflict analysis: resolve backwards along the trail until a
    /// single literal from the current decision level remains. Returns
    /// the learned (asserting) clause with the UIP at index 0 and the
    /// backjump-level literal at index 1.
    fn analyze(&mut self, conflict: usize) -> (Vec<Lit>, u32) {
        let current = self.current_level();
        let mut learnt: Vec<Lit> = vec![Lit::new(0, false)]; // slot 0 = UIP
        let mut path_count = 0u32;
        let mut resolve_on: Option<Lit> = None;
        let mut confl = conflict;
        let mut index = self.trail.len();

        loop {
            for k in 0..self.clauses[confl].lits.len() {
                self.work += 1;
                let q = self.clauses[confl].lits[k];
                if Some(q) == resolve_on {
                    continue; // the literal we are resolving away
                }
                let v = q.var();
                if !self.seen[v] && self.level[v] > 0 {
                    self.seen[v] = true;
                    self.bump(v);
                    if self.level[v] == current {
                        path_count += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            // Walk back to the most recent trail literal that participates.
            index -= 1;
            while !self.seen[self.trail[index].var()] {
                index -= 1;
                self.work += 1;
            }
            let pl = self.trail[index];
            self.seen[pl.var()] = false;
            path_count -= 1;
            if path_count == 0 {
                learnt[0] = pl.negate();
                break;
            }
            confl = self.reason[pl.var()].expect("non-UIP trail literal has a reason");
            resolve_on = Some(pl);
        }

        // Backjump to the second-highest level in the clause; put that
        // literal at index 1 so it is one of the watches.
        let mut bj_level = 0;
        for k in 1..learnt.len() {
            if self.level[learnt[k].var()] > bj_level {
                bj_level = self.level[learnt[k].var()];
                learnt.swap(1, k);
            }
        }
        for &l in &learnt[1..] {
            self.seen[l.var()] = false;
        }
        (learnt, bj_level)
    }

    /// Luby restart sequence: 1 1 2 1 1 2 4 1 1 2 1 1 2 4 8 ...
    fn luby(mut i: u64) -> u64 {
        loop {
            let mut k = 1u32;
            while (1u64 << k) - 1 <= i {
                k += 1;
            }
            k -= 1;
            if i == (1u64 << k) - 1 {
                return 1u64 << (k - 1).min(63);
            }
            i -= (1u64 << k) - 1;
        }
    }

    fn restart_threshold(&self) -> u64 {
        64 * Self::luby(self.restart_count + 1)
    }

    pub fn step(&mut self) -> Event {
        match self.status {
            Status::Sat => return Event::Sat,
            Status::Unsat => return Event::Unsat,
            Status::Running => {}
        }

        // 1. A conflict found last step: analyze, learn, backjump.
        if let Some(conflict) = self.pending_conflict.take() {
            self.conflicts += 1;
            self.conflicts_since_restart += 1;
            if self.current_level() == 0 {
                self.status = Status::Unsat; // conflict with no assumptions
                return Event::Unsat;
            }
            let from = self.current_level();
            let (learnt, bj_level) = self.analyze(conflict);
            self.var_inc /= 0.95; // VSIDS decay (by inflating future bumps)
            self.backtrack(bj_level);
            let asserting = learnt[0];
            let len = learnt.len();
            let ci = self.add_clause(learnt, true);
            self.learned += 1;
            self.enqueue(asserting, Some(ci));
            return Event::Backjump { from, to: bj_level, learned_len: len };
        }

        // 2. Propagate one trail entry.
        if self.qhead < self.trail.len() {
            let implied = self.propagate_one();
            return if self.pending_conflict.is_some() {
                Event::Conflict
            } else {
                Event::Propagate { implied }
            };
        }

        // 3. Propagation is at fixpoint: restart if due.
        if self.conflicts_since_restart >= self.restart_threshold() && self.current_level() > 0 {
            self.restart_count += 1;
            self.restarts += 1;
            self.conflicts_since_restart = 0;
            self.backtrack(0);
            return Event::Restart;
        }

        // 4. Everything assigned without conflict: satisfying assignment.
        if self.trail.len() == self.num_vars {
            debug_assert!(self.verify());
            self.status = Status::Sat;
            return Event::Sat;
        }

        // 5. Decide: highest-activity unassigned variable, saved phase.
        // (Linear scan — a real solver's heap pick is O(log n); we count
        // the work we actually do.)
        self.work += self.num_vars as u64;
        let var = (0..self.num_vars)
            .filter(|&v| self.assign[v].is_none())
            .max_by(|&a, &b| self.activity[a].total_cmp(&self.activity[b]))
            .expect("some variable is unassigned");
        self.decisions += 1;
        self.trail_lim.push(self.trail.len());
        let lit = Lit::new(var, !self.saved_phase[var]);
        self.enqueue(lit, None);
        Event::Decide(lit)
    }

    fn verify(&self) -> bool {
        self.clauses.iter().filter(|c| !c.learned).all(|c| {
            c.lits.iter().any(|&l| self.value(l) == Some(true))
        })
    }

    // --- introspection for the UI ---

    pub fn trail_len(&self) -> usize {
        self.trail.len()
    }
    pub fn decision_level(&self) -> u32 {
        self.current_level()
    }
    pub fn var_state(&self, v: usize) -> (Option<bool>, u32, bool) {
        (self.assign[v], self.level[v], self.is_decision[v])
    }
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }
}
