//! Sudoku as SAT — the structured counterpoint to uniform random 3-SAT.
//!
//! One-hot encoding: variable `cell * 9 + d` means "cell holds digit
//! d+1". Constraints are at-least-one per cell plus pairwise at-most-one
//! per cell/row/column/box, with the redundant at-least-one per unit per
//! digit included deliberately: it adds nothing logically but gives unit
//! propagation far more traction — exactly the kind of structure CDCL
//! exploits and WalkSAT cannot see.

use crate::cnf::{Cnf, Lit, Rng};

pub const CELLS: usize = 81;
pub const VARS: usize = CELLS * 9;

fn var(cell: usize, digit: usize) -> usize {
    cell * 9 + digit
}

fn box_of(cell: usize) -> usize {
    let (r, c) = (cell / 9, cell % 9);
    (r / 3) * 3 + c / 3
}

pub struct Puzzle {
    /// 0 = blank, 1..=9 = given.
    pub givens: [u8; CELLS],
}

/// A full valid grid via randomized backtracking, then blanked down to
/// `keep` givens. No uniqueness guarantee — fine for a solver demo.
pub fn generate(seed: u64, keep: usize) -> Puzzle {
    let mut rng = Rng::new(seed ^ 0x5D0C_0DE5);
    let mut grid = [0u8; CELLS];
    fill(&mut grid, 0, &mut rng);
    let mut order: Vec<usize> = (0..CELLS).collect();
    for i in (1..CELLS).rev() {
        order.swap(i, rng.below(i + 1));
    }
    let mut givens = [0u8; CELLS];
    for &cell in order.iter().take(keep.min(CELLS)) {
        givens[cell] = grid[cell];
    }
    Puzzle { givens }
}

fn conflicts(grid: &[u8; CELLS], cell: usize, d: u8) -> bool {
    let (r, c) = (cell / 9, cell % 9);
    (0..CELLS).any(|o| {
        grid[o] == d
            && o != cell
            && (o / 9 == r || o % 9 == c || box_of(o) == box_of(cell))
    })
}

fn fill(grid: &mut [u8; CELLS], cell: usize, rng: &mut Rng) -> bool {
    if cell == CELLS {
        return true;
    }
    let mut digits: [u8; 9] = [1, 2, 3, 4, 5, 6, 7, 8, 9];
    for i in (1..9).rev() {
        digits.swap(i, rng.below(i + 1));
    }
    for &d in &digits {
        if !conflicts(grid, cell, d) {
            grid[cell] = d;
            if fill(grid, cell + 1, rng) {
                return true;
            }
            grid[cell] = 0;
        }
    }
    false
}

pub fn encode(p: &Puzzle) -> Cnf {
    let mut clauses: Vec<Vec<Lit>> = Vec::with_capacity(12_000);
    let pos = |c, d| Lit::new(var(c, d), false);
    let neg = |c, d| Lit::new(var(c, d), true);

    // Every unit (cell / row / col / box) as its list of member cells.
    let mut units: Vec<Vec<usize>> = Vec::with_capacity(27);
    for r in 0..9 {
        units.push((0..9).map(|c| r * 9 + c).collect());
    }
    for c in 0..9 {
        units.push((0..9).map(|r| r * 9 + c).collect());
    }
    for b in 0..9 {
        units.push((0..CELLS).filter(|&cell| box_of(cell) == b).collect());
    }

    for cell in 0..CELLS {
        // Each cell holds at least one digit...
        clauses.push((0..9).map(|d| pos(cell, d)).collect());
        // ...and at most one.
        for d1 in 0..9 {
            for d2 in d1 + 1..9 {
                clauses.push(vec![neg(cell, d1), neg(cell, d2)]);
            }
        }
    }
    for unit in &units {
        for d in 0..9 {
            // Each digit at most once per unit...
            for i in 0..9 {
                for j in i + 1..9 {
                    clauses.push(vec![neg(unit[i], d), neg(unit[j], d)]);
                }
            }
            // ...and (redundantly) at least once — the propagation booster.
            clauses.push(unit.iter().map(|&cell| pos(cell, d)).collect());
        }
    }
    for cell in 0..CELLS {
        if p.givens[cell] != 0 {
            clauses.push(vec![pos(cell, (p.givens[cell] - 1) as usize)]);
        }
    }
    Cnf { num_vars: VARS, clauses }
}

/// Decode a model back to a grid: the digit whose variable is true, 0 if
/// none (partial assignments decode blanks).
#[cfg_attr(not(test), allow(dead_code))]
pub fn decode(value_of: impl Fn(usize) -> Option<bool>) -> [u8; CELLS] {
    let mut grid = [0u8; CELLS];
    for (cell, slot) in grid.iter_mut().enumerate() {
        for d in 0..9 {
            if value_of(var(cell, d)) == Some(true) {
                *slot = d as u8 + 1;
                break;
            }
        }
    }
    grid
}

/// Check a completed grid is a valid sudoku solution respecting givens.
#[cfg_attr(not(test), allow(dead_code))]
pub fn valid_solution(grid: &[u8; CELLS], p: &Puzzle) -> bool {
    (0..CELLS).all(|cell| {
        grid[cell] >= 1
            && grid[cell] <= 9
            && !conflicts(grid, cell, grid[cell])
            && (p.givens[cell] == 0 || p.givens[cell] == grid[cell])
    })
}
