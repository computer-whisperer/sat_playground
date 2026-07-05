//! Random 3-SAT instances and a tiny deterministic RNG.

/// A literal: variable index + sign, packed so it can index dense tables
/// (watch lists, occurrence lists) directly.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Lit(u32);

impl Lit {
    pub fn new(var: usize, negated: bool) -> Self {
        Lit(((var as u32) << 1) | negated as u32)
    }
    pub fn var(self) -> usize {
        (self.0 >> 1) as usize
    }
    pub fn is_neg(self) -> bool {
        self.0 & 1 == 1
    }
    pub fn negate(self) -> Lit {
        Lit(self.0 ^ 1)
    }
    /// Dense index in `0..2*num_vars`.
    pub fn idx(self) -> usize {
        self.0 as usize
    }
    /// The value this literal takes under an assignment of its variable.
    pub fn eval(self, var_value: bool) -> bool {
        var_value != self.is_neg()
    }
}

impl std::fmt::Display for Lit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}x{}", if self.is_neg() { "¬" } else { "" }, self.var())
    }
}

pub struct Cnf {
    pub num_vars: usize,
    pub clauses: Vec<Vec<Lit>>,
}

/// xorshift64* — deterministic, seedable, no dependency.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        // Avoid the all-zero fixed point and decorrelate small seeds.
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    pub fn next_u64(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }
    pub fn bool(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }
    pub fn chance(&mut self, p: f64) -> bool {
        (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64) < p
    }
}

/// Uniform random 3-SAT: `ratio * num_vars` clauses of three distinct
/// variables with random signs. Around ratio ≈ 4.26 lies the hard
/// phase-transition region.
pub fn random_3sat(num_vars: usize, ratio: f64, seed: u64) -> Cnf {
    let num_clauses = (num_vars as f64 * ratio).round() as usize;
    let mut rng = Rng::new(seed);
    let mut clauses = Vec::with_capacity(num_clauses);
    for _ in 0..num_clauses {
        let mut vars = [0usize; 3];
        vars[0] = rng.below(num_vars);
        loop {
            vars[1] = rng.below(num_vars);
            if vars[1] != vars[0] {
                break;
            }
        }
        loop {
            vars[2] = rng.below(num_vars);
            if vars[2] != vars[0] && vars[2] != vars[1] {
                break;
            }
        }
        clauses.push(vars.iter().map(|&v| Lit::new(v, rng.bool())).collect());
    }
    Cnf { num_vars, clauses }
}
