//! Per-object state that `randclass!` embeds in every generated struct: the
//! object's own RNG (random stability), rand_mode / constraint_mode switches,
//! randc cycle state, solver mode and the stats of the last solve.

use crate::problem::Problem;
use crate::rng::{fork_global, Rng};
use crate::hybrid::SolverCache;
use crate::solver::{solve_cached, Mode, RandError, RandcState, Stats};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
pub struct ClassState {
    pub rng: Rng,
    rand_off: HashSet<String>,
    cons_off: HashSet<String>,
    randc: HashMap<String, RandcState>,
    pub mode: Mode,
    pub last_stats: Stats,
}

thread_local! {
    /// Compiled constraint partitions, shared by all objects on this thread
    /// (keys are structural, so objects of the same class share BDDs).
    static CACHE: std::cell::RefCell<SolverCache> = std::cell::RefCell::new(SolverCache::default());
}

impl Default for ClassState {
    fn default() -> Self {
        ClassState {
            rng: fork_global(),
            rand_off: HashSet::new(),
            cons_off: HashSet::new(),
            randc: HashMap::new(),
            mode: Mode::default(),
            last_stats: Stats::default(),
        }
    }
}

impl ClassState {
    pub fn is_rand_on(&self, field: &str) -> bool {
        !self.rand_off.contains(field)
    }
    pub fn constraint_on(&self, block: &str) -> bool {
        !self.cons_off.contains(block)
    }
    pub fn set_rand_mode(&mut self, field: &str, on: bool) {
        if on {
            self.rand_off.remove(field);
        } else {
            self.rand_off.insert(field.to_string());
        }
    }
    pub fn set_constraint_mode(&mut self, block: &str, on: bool) {
        if on {
            self.cons_off.remove(block);
        } else {
            self.cons_off.insert(block.to_string());
        }
    }
    pub fn srandom(&mut self, seed: u64) {
        self.rng = Rng::new(seed);
    }
    pub fn solve(&mut self, p: &Problem) -> Result<Vec<i128>, RandError> {
        let mut stats = Stats::default();
        let r = CACHE.with(|c| solve_cached(p, &mut self.rng, &mut self.randc, self.mode, &mut stats, &mut c.borrow_mut()));
        self.last_stats = stats;
        r
    }
}
