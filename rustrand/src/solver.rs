//! The solver.
//!
//! Strategy: randomized backtracking search over variables in a fixed order,
//! with per-variable domain narrowing (interval reasoning on simple
//! comparisons / `inside`) and three-valued forward checking.
//!
//! The interesting part is *how a value is picked* at each step, because that
//! is what decides the distribution of solutions (and is exactly where
//! "a solver" and "a constrained-random solver" differ):
//!
//! * `randc` vars: next value of the current random permutation that is still
//!   feasible (IEEE 1800 18.4.2: randc vars are solved first).
//! * `solve a before b`: `a` is drawn uniformly among its *feasible* values,
//!   ignoring how many solutions each value leads to (18.5.10).
//! * `dist` vars: drawn by weight among feasible values (18.5.4).
//! * everything else:
//!     - `Mode::Uniform` — each candidate value is weighted by the number of
//!       complete solutions it leads to, giving a uniform distribution over
//!       the joint solution space, which is what the LRM asks for (18.5.10:
//!       "...each legal combination of values has an equal probability").
//!       Counting is exponential in general, so it is capped; on overflow the
//!       solver falls back to Fast for that step (recorded in `Stats`).
//!     - `Mode::Fast` — each candidate value is equally likely. Cheap, but the
//!       joint distribution then depends on variable order: this is the skew
//!       that "find *a* solution" solvers exhibit.

use crate::domain::IntervalSet;
use crate::expr::{Expr, V};
use crate::problem::{CKind, Problem};
use crate::hybrid::{solve_hybrid, SolverCache};
use crate::propagate::{propagate, Iv};
use crate::rng::Rng;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Mode {
    /// Partition the problem; solve each partition with a cached BDD when
    /// it fits (exact LRM semantics), Z3 for nonlinear partitions, and the
    /// Uniform search otherwise.
    #[default]
    Hybrid,
    /// Search only, weighting values by solution counts (capped).
    Uniform,
    /// Search only, each variable uniform in turn.
    Fast,
}

#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// Search nodes visited (one per tentative variable assignment level).
    pub nodes: u64,
    /// Values tried and abandoned.
    pub backtracks: u64,
    /// Times uniform counting gave up and fell back to per-variable uniform.
    pub uniform_fallbacks: u64,
    /// Soft constraints that had to be dropped, as "block" names.
    pub soft_dropped: Vec<String>,
    /// Number of full search attempts (soft-constraint resolution can need
    /// several).
    pub attempts: u32,
    /// Hybrid mode: partitions solved by each engine, BDD cache hits, and
    /// the largest BDD built (nodes).
    pub bdd_parts: u64,
    pub search_parts: u64,
    pub smt_parts: u64,
    pub cache_hits: u64,
    pub bdd_nodes: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RandError {
    /// The hard constraints have no solution. `blocks` is a minimal set of
    /// constraint blocks that conflict (deletion-based unsat core).
    Unsat { blocks: Vec<String> },
    /// Search budget exhausted before a solution was found.
    Budget,
    /// Malformed problem (bad index, solve-before cycle, huge randc, ...).
    Invalid(String),
}

impl fmt::Display for RandError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RandError::Unsat { blocks } => {
                write!(f, "randomize() failed: constraints conflict: {}", blocks.join(", "))
            }
            RandError::Budget => write!(f, "randomize() failed: solver search budget exhausted"),
            RandError::Invalid(m) => write!(f, "randomize() failed: {m}"),
        }
    }
}
impl std::error::Error for RandError {}

/// Per-variable `randc` cycle state, persisted across randomize() calls.
#[derive(Clone, Debug, Default)]
pub struct RandcState {
    lo: i128,
    hi: i128,
    perm: Vec<i128>,
    pos: usize,
}

const ENUM_LIMIT: u128 = 1 << 12;
const RANDC_LIMIT: u128 = 1 << 16;
const DEFAULT_BUDGET: u64 = 2_000_000;
const COUNT_CAP: u64 = 100_000;
const LAZY_TRIES: usize = 64;
const SCAN_LIMIT: u64 = 1 << 18;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Policy {
    Randc,
    Dist(usize),
    Before,
    Free,
}

#[derive(Clone, Copy, Debug)]
struct Seg {
    lo: i128,
    hi: i128,
    w: f64,
}
impl Seg {
    fn size(&self) -> u128 {
        (self.hi as u128).wrapping_sub(self.lo as u128).wrapping_add(1)
    }
}

enum Cands {
    List(Rc<Vec<(i128, f64)>>),
    Lazy(Vec<Seg>),
}

pub(crate) enum Outcome {
    Sat(Vec<i128>),
    Unsat,
    Budget,
}

struct Search<'a> {
    p: &'a Problem,
    exprs: Vec<Expr>,
    var_cons: Vec<Vec<usize>>,
    order: Vec<usize>,
    policy: Vec<Policy>,
    randc_lists: &'a [Option<Vec<i128>>],
    asg: Vec<Option<i128>>,
    rng: &'a mut Rng,
    mode: Mode,
    nodes: u64,
    budget: u64,
    backtracks: u64,
    fallbacks: u64,
    /// vars sharing at least one constraint with each var
    nbrs: Vec<Vec<usize>>,
    /// for count memoisation: vars in order[..k] connected to order[k..]
    frontier: Vec<Vec<usize>>,
    cand_cache: HashMap<(usize, Vec<Option<i128>>), Rc<Vec<(i128, f64)>>>,
    count_cache: HashMap<(usize, Vec<Option<i128>>), f64>,
    /// current [min,max] bounds per variable (from propagation)
    bounds: Vec<Iv>,
}

impl<'a> Search<'a> {
    fn setup_caches(&mut self) {
        let n = self.p.vars.len();
        let mut nbrs = vec![HashSet::new(); n];
        for e in &self.exprs {
            let vs = e.vars();
            for &a in &vs {
                for &b in &vs {
                    if a != b {
                        nbrs[a].insert(b);
                    }
                }
            }
        }
        self.nbrs = nbrs
            .into_iter()
            .map(|s| {
                let mut v: Vec<usize> = s.into_iter().collect();
                v.sort_unstable();
                v
            })
            .collect();
        let m = self.order.len();
        self.frontier = (0..=m)
            .map(|k| {
                let later: HashSet<usize> = self.order[k..].iter().copied().collect();
                let mut f: Vec<usize> = self.order[..k]
                    .iter()
                    .copied()
                    .filter(|&u| self.nbrs[u].iter().any(|w| later.contains(w)))
                    .collect();
                f.sort_unstable();
                f
            })
            .collect();
    }

    fn check(&mut self, v: usize, val: i128) -> bool {
        self.asg[v] = Some(val);
        let ok = self.var_cons[v]
            .iter()
            .all(|&c| !matches!(self.exprs[c].eval3(&self.asg), V::K(0) | V::E));
        self.asg[v] = None;
        ok
    }

    fn narrowed(&self, v: usize) -> IntervalSet {
        let vi = &self.p.vars[v];
        let (bl, bh) = self.bounds[v];
        let mut set = IntervalSet::range(vi.lo.max(bl), vi.hi.min(bh));
        for &c in &self.var_cons[v] {
            if let Some(s) = self.exprs[c].narrow(v, vi.lo, vi.hi, &self.asg) {
                set = set.intersect(&s);
                if set.is_empty() {
                    break;
                }
            }
        }
        set
    }

    fn segments(&self, v: usize) -> Vec<Seg> {
        let set = self.narrowed(v);
        if let Policy::Dist(ci) = self.policy[v] {
            if let CKind::Dist { guard, items, .. } = &self.p.cons[ci].kind {
                let active = match guard {
                    None => true,
                    Some(g) => matches!(g.eval3(&self.asg), V::K(x) if x != 0),
                };
                if active {
                    let mut segs = vec![];
                    for it in items {
                        let (lo, hi, w) = match (
                            it.lo.eval3(&self.asg),
                            it.hi.eval3(&self.asg),
                            it.weight.eval3(&self.asg),
                        ) {
                            (V::K(a), V::K(b), V::K(w)) => (a, b, w),
                            _ => continue,
                        };
                        if w <= 0 || lo > hi {
                            continue;
                        }
                        let size = (hi as u128).wrapping_sub(lo as u128).wrapping_add(1) as f64;
                        let wpv = if it.per_range { w as f64 / size } else { w as f64 };
                        for &(a, b) in &set.intersect(&IntervalSet::range(lo, hi)).iv {
                            segs.push(Seg { lo: a, hi: b, w: wpv });
                        }
                    }
                    return segs;
                }
            }
        }
        set.iv.iter().map(|&(lo, hi)| Seg { lo, hi, w: 1.0 }).collect()
    }

    fn candidates(&mut self, v: usize) -> Cands {
        let mut kv: Vec<Option<i128>> = self.nbrs[v].iter().map(|&u| self.asg[u]).collect();
        kv.push(Some(self.bounds[v].0));
        kv.push(Some(self.bounds[v].1));
        let key = (v, kv);
        if let Some(c) = self.cand_cache.get(&key) {
            return Cands::List(c.clone());
        }
        let r = self.candidates_uncached(v);
        if let Cands::List(l) = &r {
            if self.cand_cache.len() < 200_000 {
                self.cand_cache.insert(key, l.clone());
            }
        }
        r
    }

    fn candidates_uncached(&mut self, v: usize) -> Cands {
        let segs = self.segments(v);
        if self.policy[v] == Policy::Randc {
            let list: Vec<i128> = self.randc_lists[v].clone().unwrap_or_default();
            let mut out = vec![];
            for x in list {
                if segs.iter().any(|s| s.lo <= x && x <= s.hi) && self.check(v, x) {
                    out.push((x, 1.0));
                }
            }
            return Cands::List(Rc::new(out));
        }
        let total: u128 = segs.iter().map(|s| s.size()).fold(0u128, |a, b| a.saturating_add(b));
        if total <= ENUM_LIMIT {
            let mut out = Vec::with_capacity(total as usize);
            for s in &segs {
                let mut x = s.lo;
                loop {
                    if self.check(v, x) {
                        out.push((x, s.w));
                    }
                    if x == s.hi {
                        break;
                    }
                    x += 1;
                }
            }
            Cands::List(Rc::new(out))
        } else {
            Cands::Lazy(segs)
        }
    }

    fn draw_from_segs(&mut self, segs: &[Seg]) -> i128 {
        let total: f64 = segs.iter().map(|s| s.w * s.size() as f64).sum();
        let mut r = self.rng.f64() * total;
        for s in segs {
            let m = s.w * s.size() as f64;
            if r < m {
                return self.rng.range(s.lo, s.hi);
            }
            r -= m;
        }
        let s = segs.last().unwrap();
        self.rng.range(s.lo, s.hi)
    }

    /// Sample a feasible value from a large domain: rejection sampling first,
    /// then a bounded linear scan from a random start (which still lands
    /// uniformly for periodic constraints like alignment).
    fn sample_lazy(&mut self, v: usize, segs: &[Seg], tried: &HashSet<i128>) -> Option<i128> {
        if segs.is_empty() {
            return None;
        }
        for _ in 0..64 {
            let x = self.draw_from_segs(segs);
            if !tried.contains(&x) && self.check(v, x) {
                return Some(x);
            }
        }
        let start = self.draw_from_segs(segs);
        let mut si = segs.iter().position(|s| s.lo <= start && start <= s.hi).unwrap_or(0);
        let mut x = start;
        let mut steps = 0u64;
        while steps < SCAN_LIMIT {
            if !tried.contains(&x) && self.check(v, x) {
                return Some(x);
            }
            steps += 1;
            if x >= segs[si].hi {
                si = (si + 1) % segs.len();
                x = segs[si].lo;
            } else {
                x += 1;
            }
        }
        None
    }

    fn pick_weighted(&mut self, list: &[(i128, f64)]) -> Option<usize> {
        let total: f64 = list.iter().map(|c| c.1).sum();
        if !(total > 0.0) {
            return None;
        }
        let mut r = self.rng.f64() * total;
        for (i, c) in list.iter().enumerate() {
            if c.1 <= 0.0 {
                continue;
            }
            if r < c.1 {
                return Some(i);
            }
            r -= c.1;
        }
        list.iter().rposition(|c| c.1 > 0.0)
    }

    /// Number of complete solutions for order[k..] under the current partial
    /// assignment, or None if the count cap is exceeded / not countable.
    fn count(&mut self, k: usize, cap: &mut u64) -> Option<f64> {
        if k == self.order.len() {
            return Some(1.0);
        }
        if *cap == 0 {
            return None;
        }
        *cap -= 1;
        let key = (k, self.frontier[k].iter().map(|&u| self.asg[u]).collect::<Vec<_>>());
        if let Some(&c) = self.count_cache.get(&key) {
            return Some(c);
        }
        let v = self.order[k];
        let r = match self.candidates(v) {
            Cands::List(list) => {
                let mut s = 0.0;
                for &(x, _) in list.iter() {
                    self.asg[v] = Some(x);
                    let c = self.count(k + 1, cap);
                    self.asg[v] = None;
                    s += c?;
                }
                Some(s)
            }
            Cands::Lazy(segs) => {
                if k + 1 != self.order.len() {
                    return None;
                }
                // Last variable with a huge domain: estimate by sampling.
                let total: f64 = segs.iter().map(|s| s.size() as f64).sum();
                let n = 256;
                let mut pass = 0;
                for _ in 0..n {
                    let s = segs.clone();
                    let x = self.draw_from_segs(&s);
                    if self.check(v, x) {
                        pass += 1;
                    }
                }
                if pass == 0 {
                    let found = self.sample_lazy(v, &segs, &HashSet::new()).is_some();
                    return Some(if found { 1.0 } else { 0.0 });
                }
                Some(total * pass as f64 / n as f64)
            }
        };
        if let Some(c) = r {
            if self.count_cache.len() < 200_000 {
                self.count_cache.insert(key, c);
            }
        }
        r
    }

    /// Assign v = x, propagate bounds, recurse; undo on failure.
    fn try_value(&mut self, k: usize, v: usize, x: i128) -> Result<bool, ()> {
        let saved = self.bounds.clone();
        self.asg[v] = Some(x);
        self.bounds[v] = (x, x);
        if propagate(&self.exprs, &self.asg, &mut self.bounds) && self.search(k + 1)? {
            return Ok(true);
        }
        self.bounds = saved;
        self.asg[v] = None;
        self.backtracks += 1;
        Ok(false)
    }

    /// Exact counting is exponential; skip it when the remaining search space
    /// (excluding the last var, which is counted/estimated directly) is large.
    fn too_big_to_count(&self, k: usize) -> bool {
        let m = self.order.len();
        let mut est = 1.0f64;
        for j in (k + 1)..m.saturating_sub(1) {
            let (lo, hi) = self.bounds[self.order[j]];
            est *= (hi - lo + 1) as f64;
            if est > 1.0e3 {
                return true;
            }
        }
        false
    }

    fn search(&mut self, k: usize) -> Result<bool, ()> {
        if k == self.order.len() {
            return Ok(true);
        }
        self.nodes += 1;
        if self.nodes > self.budget {
            return Err(());
        }
        let v = self.order[k];
        match self.candidates(v) {
            Cands::List(list) => {
                let mut list: Vec<(i128, f64)> = (*list).clone();
                if self.policy[v] == Policy::Randc {
                    for (x, _) in list {
                        if self.try_value(k, v, x)? {
                            return Ok(true);
                        }
                    }
                    self.asg[v] = None;
                    return Ok(false);
                }
                if self.mode == Mode::Uniform
                    && self.policy[v] == Policy::Free
                    && list.len() > 1
                    && !self.too_big_to_count(k)
                {
                    let mut cap = COUNT_CAP;
                    let mut counts = Vec::with_capacity(list.len());
                    let mut ok = true;
                    for i in 0..list.len() {
                        self.asg[v] = Some(list[i].0);
                        let c = self.count(k + 1, &mut cap);
                        self.asg[v] = None;
                        match c {
                            Some(c) => counts.push(c),
                            None => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok {
                        for (c, n) in list.iter_mut().zip(counts) {
                            c.1 *= n;
                        }
                    } else {
                        self.fallbacks += 1;
                    }
                } else if self.mode == Mode::Uniform && self.policy[v] == Policy::Free && list.len() > 1 {
                    self.fallbacks += 1;
                }
                while let Some(i) = self.pick_weighted(&list) {
                    let (x, _) = list.swap_remove(i);
                    if self.try_value(k, v, x)? {
                        return Ok(true);
                    }
                }
            }
            Cands::Lazy(segs) => {
                let mut tried = HashSet::new();
                for _ in 0..LAZY_TRIES {
                    let Some(x) = self.sample_lazy(v, &segs, &tried) else { break };
                    tried.insert(x);
                    if self.try_value(k, v, x)? {
                        return Ok(true);
                    }
                }
            }
        }
        self.asg[v] = None;
        Ok(false)
    }
}

/// Which constraints participate in one attempt.
struct Selection<'s> {
    softs: &'s [usize],
    skip_blocks: &'s HashSet<String>,
}

#[allow(clippy::too_many_arguments)]
fn attempt(
    p: &Problem,
    full: &Problem,
    sel: &Selection,
    rng: &mut Rng,
    mode: Mode,
    randc_lists: &[Option<Vec<i128>>],
    stats: &mut Stats,
    cache: &mut SolverCache,
) -> Result<Outcome, RandError> {
    stats.attempts += 1;
    let n = p.vars.len();
    let mut exprs = vec![];
    let mut dist_of: Vec<Option<usize>> = vec![None; n];
    for (ci, c) in p.cons.iter().enumerate() {
        if sel.skip_blocks.contains(&c.block) {
            continue;
        }
        match &c.kind {
            CKind::Hard(e) => exprs.push(e.clone()),
            CKind::Soft(e) => {
                if sel.softs.contains(&ci) {
                    exprs.push(e.clone())
                }
            }
            CKind::Dist { var, .. } => {
                if dist_of[*var].is_none() {
                    dist_of[*var] = Some(ci);
                }
            }
        }
    }
    // ---- policies & variable order -------------------------------------
    let mut policy = vec![Policy::Free; n];
    for v in 0..n {
        if let Some(ci) = dist_of[v] {
            policy[v] = Policy::Dist(ci);
        }
    }
    for &(a, _) in &p.before {
        if policy[a] == Policy::Free {
            policy[a] = Policy::Before;
        }
    }
    for v in 0..n {
        if p.vars[v].cyclic {
            policy[v] = Policy::Randc;
        }
    }
    let mut order: Vec<usize> = (0..n).filter(|&v| policy[v] == Policy::Randc).collect();
    // topological order of solve-before LHS vars
    let lhs: Vec<usize> = (0..n).filter(|&v| policy[v] == Policy::Before).collect();
    let mut placed: HashSet<usize> = order.iter().copied().collect();
    let mut remaining = lhs.clone();
    while !remaining.is_empty() {
        let pos = remaining.iter().position(|&v| {
            !p.before.iter().any(|&(a, b)| b == v && !placed.contains(&a) && remaining.contains(&a))
        });
        match pos {
            Some(i) => {
                let v = remaining.remove(i);
                placed.insert(v);
                order.push(v);
            }
            None => return Err(RandError::Invalid("cycle in solve...before ordering".into())),
        }
    }
    for v in 0..n {
        if matches!(policy[v], Policy::Dist(_)) && !placed.contains(&v) {
            placed.insert(v);
            order.push(v);
        }
    }
    if mode == Mode::Hybrid {
        return solve_hybrid(p, full, &exprs, &policy, &order, randc_lists, rng, stats, cache);
    }
    let all: Vec<usize> = (0..n).collect();
    run_search(p, exprs, policy, order, &all, randc_lists, rng, mode, stats)
}

/// Run the search engine over the variables in `subset` (the constraints in
/// `exprs` must only mention those). `top` = randc / solve-before / dist vars
/// in the order they must be chosen.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_search(
    p: &Problem,
    exprs: Vec<Expr>,
    policy: Vec<Policy>,
    top: Vec<usize>,
    subset: &[usize],
    randc_lists: &[Option<Vec<i128>>],
    rng: &mut Rng,
    mode: Mode,
    stats: &mut Stats,
) -> Result<Outcome, RandError> {
    let n = p.vars.len();
    let mut var_cons = vec![vec![]; n];
    for (i, e) in exprs.iter().enumerate() {
        for v in e.vars() {
            var_cons[v].push(i);
        }
    }
    // state inputs are simply known values for the search
    let mut order: Vec<usize> = top.into_iter().filter(|&v| p.vars[v].state.is_none()).collect();
    let mut placed: HashSet<usize> = order.iter().copied().collect();
    placed.extend((0..n).filter(|&v| p.vars[v].state.is_some()));
    let mode = if mode == Mode::Hybrid { Mode::Uniform } else { mode };
    let mut s = Search {
        p,
        exprs,
        var_cons,
        order: vec![],
        policy,
        randc_lists,
        asg: p.vars.iter().map(|v| v.state).collect(),
        rng,
        mode,
        nodes: 0,
        budget: DEFAULT_BUDGET,
        backtracks: 0,
        fallbacks: 0,
        nbrs: vec![vec![]; n],
        frontier: vec![],
        cand_cache: HashMap::new(),
        count_cache: HashMap::new(),
        bounds: p.vars.iter().map(|v| (v.lo, v.hi)).collect(),
    };
    if !propagate(&s.exprs, &s.asg, &mut s.bounds) {
        stats.nodes += 1;
        return Ok(Outcome::Unsat);
    }
    s.setup_caches();
    // free vars: smallest (narrowed) domain first — fail-first, and keeps
    // big-domain vars last where uniform counting can estimate them.
    let mut free: Vec<(u128, usize)> = subset
        .iter()
        .copied()
        .filter(|v| !placed.contains(v))
        .map(|v| (s.narrowed(v).size(), v))
        .collect();
    free.sort();
    order.extend(free.into_iter().map(|(_, v)| v));
    s.order = order;
    s.setup_caches();

    let r = s.search(0);
    stats.nodes += s.nodes;
    stats.backtracks += s.backtracks;
    stats.uniform_fallbacks += s.fallbacks;
    Ok(match r {
        Err(()) => Outcome::Budget,
        Ok(false) => Outcome::Unsat,
        Ok(true) => Outcome::Sat(s.asg.iter().map(|x| x.unwrap_or(0)).collect()),
    })
}

fn randc_lists(
    p: &Problem,
    randc: &mut HashMap<String, RandcState>,
    rng: &mut Rng,
    fresh: bool,
) -> Result<Vec<Option<Vec<i128>>>, RandError> {
    let mut out = vec![None; p.vars.len()];
    for (i, vi) in p.vars.iter().enumerate() {
        if !vi.cyclic {
            continue;
        }
        let size = (vi.hi as u128).wrapping_sub(vi.lo as u128).wrapping_add(1);
        if size > RANDC_LIMIT {
            return Err(RandError::Invalid(format!(
                "randc variable '{}' has {} values; limit is {}",
                vi.name, size, RANDC_LIMIT
            )));
        }
        let st = randc.entry(vi.name.clone()).or_default();
        if fresh || st.perm.is_empty() || st.lo != vi.lo || st.hi != vi.hi || st.pos >= st.perm.len() {
            st.lo = vi.lo;
            st.hi = vi.hi;
            st.perm = (vi.lo..=vi.hi).collect();
            rng.shuffle(&mut st.perm);
            st.pos = 0;
        }
        out[i] = Some(st.perm[st.pos..].to_vec());
    }
    Ok(out)
}

fn commit_randc(p: &Problem, randc: &mut HashMap<String, RandcState>, sol: &[i128]) {
    for (i, vi) in p.vars.iter().enumerate() {
        if !vi.cyclic {
            continue;
        }
        if let Some(st) = randc.get_mut(&vi.name) {
            if let Some(j) = st.perm[st.pos..].iter().position(|&x| x == sol[i]) {
                st.perm.swap(st.pos, st.pos + j);
                st.pos += 1;
            }
        }
    }
}

/// Solve a problem. `randc` carries cyclic-variable state between calls.
pub fn solve(
    p: &Problem,
    rng: &mut Rng,
    randc: &mut HashMap<String, RandcState>,
    mode: Mode,
    stats: &mut Stats,
) -> Result<Vec<i128>, RandError> {
    solve_cached(p, rng, randc, mode, stats, &mut SolverCache::default())
}

/// `solve` with a reusable cache of compiled partitions (BDDs). Objects made
/// by `randclass!` keep one, so repeated `randomize()` calls only sample.
pub fn solve_cached(
    p: &Problem,
    rng: &mut Rng,
    randc: &mut HashMap<String, RandcState>,
    mode: Mode,
    stats: &mut Stats,
    cache: &mut SolverCache,
) -> Result<Vec<i128>, RandError> {
    *stats = Stats::default();
    // `full` keeps state inputs with their whole range (for compiling BDDs
    // that are reused across state values); `p` pins them to their values.
    let full = p;
    let fixed;
    let p = if p.vars.iter().any(|v| v.state.is_some()) {
        fixed = p.with_state_fixed();
        &fixed
    } else {
        p
    };
    // feasibility checks during soft-constraint resolution
    let check_mode = if mode == Mode::Hybrid { Mode::Hybrid } else { Mode::Fast };
    if let Some(e) = p.errors.first() {
        return Err(RandError::Invalid(e.clone()));
    }
    for vi in &p.vars {
        if vi.lo > vi.hi {
            return Err(RandError::Invalid(format!("variable '{}' has an empty domain", vi.name)));
        }
    }
    let softs: Vec<usize> = p
        .cons
        .iter()
        .enumerate()
        .filter(|(_, c)| matches!(c.kind, CKind::Soft(_)))
        .map(|(i, _)| i)
        .collect();
    let no_skip = HashSet::new();

    let try_with = |softs: &[usize], mode: Mode, rng: &mut Rng, randc: &mut HashMap<String, RandcState>, stats: &mut Stats, cache: &mut SolverCache| -> Result<Outcome, RandError> {
        let sel = Selection { softs, skip_blocks: &no_skip };
        let lists = randc_lists(p, randc, rng, false)?;
        let r = attempt(p, full, &sel, rng, mode, &lists, stats, cache)?;
        if matches!(r, Outcome::Unsat) && p.vars.iter().any(|v| v.cyclic) {
            // Remaining cycle values are all infeasible: start a new cycle.
            let lists = randc_lists(p, randc, rng, true)?;
            return attempt(p, full, &sel, rng, mode, &lists, stats, cache);
        }
        Ok(r)
    };

    // 1) Everything, including all soft constraints.
    match try_with(&softs, mode, rng, randc, stats, cache)? {
        Outcome::Sat(sol) => {
            commit_randc(p, randc, &sol);
            return Ok(sol);
        }
        Outcome::Budget => return Err(RandError::Budget),
        Outcome::Unsat => {}
    }
    // 2) Hard constraints alone must be satisfiable.
    match try_with(&[], check_mode, rng, randc, stats, cache)? {
        Outcome::Sat(_) => {}
        Outcome::Budget => return Err(RandError::Budget),
        Outcome::Unsat => return Err(unsat_core(p, full, rng, stats, check_mode, cache)),
    }
    // 3) Keep soft constraints greedily, highest priority (latest) first.
    let mut kept: Vec<usize> = vec![];
    for &s in softs.iter().rev() {
        let mut trial = kept.clone();
        trial.push(s);
        match try_with(&trial, check_mode, rng, randc, stats, cache)? {
            Outcome::Sat(_) => kept = trial,
            _ => stats.soft_dropped.push(p.cons[s].block.clone()),
        }
    }
    match try_with(&kept, mode, rng, randc, stats, cache)? {
        Outcome::Sat(sol) => {
            commit_randc(p, randc, &sol);
            Ok(sol)
        }
        Outcome::Budget => Err(RandError::Budget),
        Outcome::Unsat => Err(RandError::Budget), // should not happen
    }
}

/// Deletion-based minimal conflicting set of constraint blocks.
fn unsat_core(p: &Problem, full: &Problem, rng: &mut Rng, stats: &mut Stats, mode: Mode, cache: &mut SolverCache) -> RandError {
    let mut blocks: Vec<String> = vec![];
    for c in &p.cons {
        if !matches!(c.kind, CKind::Soft(_)) && !blocks.contains(&c.block) {
            blocks.push(c.block.clone());
        }
    }
    let mut randc = HashMap::new();
    let lists = match randc_lists(p, &mut randc, rng, true) {
        Ok(l) => l,
        Err(e) => return e,
    };
    let mut core: Vec<String> = blocks.clone();
    for b in &blocks {
        let trial: Vec<String> = core.iter().filter(|x| *x != b).cloned().collect();
        let skip: HashSet<String> = blocks.iter().filter(|x| !trial.contains(x)).cloned().collect();
        let sel = Selection { softs: &[], skip_blocks: &skip };
        if let Ok(Outcome::Unsat) = attempt(p, full, &sel, rng, mode, &lists, stats, cache) {
            core = trial;
        }
    }
    RandError::Unsat { blocks: core }
}
