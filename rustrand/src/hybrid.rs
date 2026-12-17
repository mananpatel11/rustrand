//! Hybrid solving: split the problem into independent partitions and give
//! each one the cheapest engine that handles it exactly.
//!
//! ```text
//!  partition ──► BDD   (bit-blast; built once per distinct constraint set and
//!                       cached in the object; exact LRM-uniform sampling)
//!            └─► if the BDD is unsupported or exceeds its node limit:
//!                  nonlinear (x*y, x/y) and z3 on PATH ──► SMT (z3 -in)
//!                  otherwise                          ──► search engine
//! ```
//!
//! BDD sampling implements the SV ordering rules on top of uniformity:
//! variables are laid out so that randc, solve-before and dist variables are
//! at the top of the BDD, chosen first and in that order; the remaining
//! variables are then drawn jointly-uniformly by a counting walk.

use crate::bdd::{Bdd, Ref, ONE, ZERO};
use crate::bitblast::{bits_for_size, is_nonlinear, BlastErr, Blaster, VarBits};
#[allow(unused_imports)]
use std::fmt::Debug;
use crate::expr::{Expr, V};
use crate::problem::{CKind, Problem};
use crate::rng::Rng;
use crate::smt;
use crate::solver::{run_search, Mode, Outcome, Policy, RandError, Stats};
use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

fn node_limit() -> usize {
    std::env::var("RUSTRAND_BDD_LIMIT").ok().and_then(|s| s.parse().ok()).unwrap_or(4 << 20)
}
const CACHE_NODE_BUDGET: usize = 16 << 20;
/// Wall-clock budget for one BDD build; past it the partition is marked
/// "not BDD-able" (cached) and goes to search / SMT.
const BUILD_BUDGET_MS: u64 = 1500;
const DIST_ENUM_LIMIT: u128 = 1 << 16;

pub(crate) struct BddPart {
    bdd: Bdd,
    root: Ref,
    counts: Vec<f64>,
    /// variables in level order; the first `ntop` are chosen one at a time
    vars: Vec<VarBits>,
    ntop: usize,
}

pub(crate) enum Entry {
    Bdd(BddPart),
    Unsupported,
}

/// Per-object cache of compiled partitions (BDDs or "not BDD-able" verdicts).
#[derive(Clone, Default)]
pub struct SolverCache {
    entries: HashMap<u64, Rc<Entry>>,
    nodes: usize,
}

impl std::fmt::Debug for SolverCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "SolverCache({} partitions, {} BDD nodes)", self.entries.len(), self.nodes)
    }
}

struct Uf(Vec<usize>);
impl Uf {
    fn find(&mut self, x: usize) -> usize {
        let mut r = x;
        while self.0[r] != r {
            r = self.0[r];
        }
        let mut y = x;
        while self.0[y] != r {
            let n = self.0[y];
            self.0[y] = r;
            y = n;
        }
        r
    }
    fn union(&mut self, a: usize, b: usize) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.0[ra] = rb;
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn solve_hybrid(
    p: &Problem,
    full: &Problem,
    exprs: &[Expr],
    policy: &[Policy],
    top_order: &[usize],
    randc_lists: &[Option<Vec<i128>>],
    rng: &mut Rng,
    stats: &mut Stats,
    cache: &mut SolverCache,
) -> Result<Outcome, RandError> {
    let n = p.vars.len();
    let is_state = |v: usize| full.vars[v].state.is_some();
    // state inputs are known: they never join two partitions together
    let mut asg: Vec<Option<i128>> = (0..n).map(|v| full.vars[v].state).collect();
    let mut uf = Uf((0..n).collect());
    let mut expr_vars = Vec::with_capacity(exprs.len());
    for e in exprs {
        let all = e.vars();
        let vs: Vec<usize> = all.iter().copied().filter(|&v| !is_state(v)).collect();
        if vs.is_empty() && !matches!(e.eval3(&asg), V::K(x) if x != 0) {
            return Ok(Outcome::Unsat);
        }
        for w in vs.windows(2) {
            uf.union(w[0], w[1]);
        }
        expr_vars.push((vs, all));
    }
    let mut comps: HashMap<usize, Vec<usize>> = HashMap::new();
    for v in (0..n).filter(|&v| !is_state(v)) {
        let r = uf.find(v);
        comps.entry(r).or_default().push(v);
    }
    let mut comps: Vec<Vec<usize>> = comps.into_values().collect();
    comps.sort();

    for comp in comps {
        let root = uf.find(comp[0]);
        let mut cexprs: Vec<Expr> = vec![];
        let mut states: Vec<usize> = vec![];
        for (e, (vs, all)) in exprs.iter().zip(&expr_vars) {
            if !vs.is_empty() && uf.find(vs[0]) == root {
                cexprs.push(e.clone());
                states.extend(all.iter().copied().filter(|&v| is_state(v)));
            }
        }
        states.sort_unstable();
        states.dedup();
        // state inputs first (their values are plugged in), then the
        // variables SV says to choose first, then the rest
        let mut top: Vec<usize> = states.clone();
        top.extend(top_order.iter().copied().filter(|v| comp.contains(v)));
        let mut comp_all = comp.clone();
        comp_all.extend(states.iter().copied());
        comp_all.sort_unstable();
        let comp = comp_all;

        // 1) BDD
        let key = partition_key(full, &cexprs, &comp, &top, policy);
        let entry = match cache.entries.get(&key) {
            Some(e) => {
                stats.cache_hits += 1;
                e.clone()
            }
            None => {
                let e = Rc::new(build(full, &cexprs, &comp, &top, policy));
                if let Entry::Bdd(b) = &*e {
                    cache.nodes += b.bdd.len();
                    stats.bdd_nodes = stats.bdd_nodes.max(b.bdd.len() as u64);
                }
                if cache.nodes > CACHE_NODE_BUDGET {
                    cache.entries.clear();
                    cache.nodes = 0;
                }
                cache.entries.insert(key, e.clone());
                e
            }
        };
        if let Entry::Bdd(part) = &*entry {
            stats.bdd_parts += 1;
            if !sample(part, full, policy, randc_lists, rng, &mut asg) {
                return Ok(Outcome::Unsat);
            }
            continue;
        }

        // 2) SMT for nonlinear arithmetic
        if cexprs.iter().any(is_nonlinear) && smt::available() {
            match smt::solve(full, &comp, &cexprs, policy, &top, randc_lists, rng, key) {
                Some(Some(vals)) => {
                    stats.smt_parts += 1;
                    for (v, x) in vals {
                        if !is_state(v) {
                            asg[v] = Some(x);
                        }
                    }
                    continue;
                }
                Some(None) => return Ok(Outcome::Unsat),
                None => {} // unknown / unsupported: fall through to search
            }
        }

        // 3) search
        stats.search_parts += 1;
        match run_search(p, cexprs, policy.to_vec(), top, &comp, randc_lists, rng, Mode::Uniform, stats)? {
            Outcome::Sat(vals) => {
                for &v in &comp {
                    if !is_state(v) {
                        asg[v] = Some(vals[v]);
                    }
                }
            }
            other => return Ok(other),
        }
    }
    Ok(Outcome::Sat(asg.into_iter().map(|x| x.unwrap()).collect()))
}

fn partition_key(p: &Problem, exprs: &[Expr], comp: &[usize], top: &[usize], policy: &[Policy]) -> u64 {
    let mut h = DefaultHasher::new();
    for e in exprs {
        e.hash_into(&mut h);
    }
    for &v in comp {
        let vi = &p.vars[v];
        (v, vi.lo, vi.hi, vi.cyclic, vi.state.is_some()).hash(&mut h);
        match policy[v] {
            Policy::Dist(ci) => {
                if let CKind::Dist { guard, items, .. } = &p.cons[ci].kind {
                    1u8.hash(&mut h);
                    if let Some(g) = guard {
                        g.hash_into(&mut h);
                    }
                    for it in items {
                        it.lo.hash_into(&mut h);
                        it.hi.hash_into(&mut h);
                        it.weight.hash_into(&mut h);
                        it.per_range.hash(&mut h);
                    }
                }
            }
            Policy::Randc => 2u8.hash(&mut h),
            Policy::Before => 3u8.hash(&mut h),
            Policy::Free => 4u8.hash(&mut h),
        }
    }
    top.hash(&mut h);
    h.finish()
}

fn build(p: &Problem, exprs: &[Expr], comp: &[usize], top: &[usize], policy: &[Policy]) -> Entry {
    // layout: chosen-first vars at the top, then the rest in declaration order
    let mut order: Vec<usize> = top.to_vec();
    order.extend(comp.iter().copied().filter(|v| !top.contains(v)));
    let mut vars = Vec::with_capacity(order.len());
    let mut lookup: Vec<Option<VarBits>> = vec![None; p.vars.len()];
    let mut level = 0u32;
    for &v in &order {
        let vi = &p.vars[v];
        let size = (vi.hi as u128).wrapping_sub(vi.lo as u128).wrapping_add(1);
        if size == 0 {
            return Entry::Unsupported; // full 128-bit domain
        }
        if matches!(policy[v], Policy::Dist(_) | Policy::Randc) && size > DIST_ENUM_LIMIT {
            if std::env::var("RUSTRAND_DEBUG").is_ok() {
                eprintln!("rustrand: dist/randc variable '{}' has too many values for the BDD engine", vi.name);
            }
            return Entry::Unsupported;
        }
        let vb = VarBits { var: v, first: level, nb: bits_for_size(size), lo: vi.lo, hi: vi.hi };
        level += vb.nb;
        lookup[v] = Some(vb);
        vars.push(vb);
    }
    let mut bdd = Bdd::new(level, node_limit());
    bdd.set_deadline(std::time::Instant::now() + std::time::Duration::from_millis(BUILD_BUDGET_MS));
    let root = {
        let mut bl = Blaster { bdd: &mut bdd, vars: &lookup };
        let mut root = ONE;
        let mut go = || -> Result<Ref, BlastErr> {
            for vb in &vars {
                let d = bl.domain(vb)?;
                root = bl.bdd.and(root, d)?;
            }
            for e in exprs {
                let t = bl.truth_of(e)?;
                root = bl.bdd.and(root, t)?;
                if root == ZERO {
                    break;
                }
            }
            Ok(root)
        };
        match go() {
            Ok(r) => r,
            Err(e) => {
                if std::env::var("RUSTRAND_DEBUG").is_ok() {
                    let names: Vec<&str> = comp.iter().map(|&v| p.vars[v].name.as_str()).collect();
                    eprintln!("rustrand: partition {names:?} not BDD-able: {e:?}");
                }
                return Entry::Unsupported;
            }
        }
    };
    bdd.shrink_caches();
    let counts = bdd.counts();
    Entry::Bdd(BddPart { bdd, root, counts, ntop: top.len(), vars })
}

/// Draw one solution of a partition from its BDD.
fn sample(
    part: &BddPart,
    p: &Problem,
    policy: &[Policy],
    randc_lists: &[Option<Vec<i128>>],
    rng: &mut Rng,
    asg: &mut [Option<i128>],
) -> bool {
    let b = &part.bdd;
    let mut f = part.root;
    if f == ZERO {
        return false;
    }
    let mut level = 0u32;
    for vb in &part.vars[..part.ntop] {
        let size = (vb.hi - vb.lo) as u128 + 1;
        let u: u128 = if let Some(x) = p.vars[vb.var].state {
            // plug in the current state value
            if b.follow(f, level, vb.nb, (x - vb.lo) as u128) == ZERO {
                return false;
            }
            (x - vb.lo) as u128
        } else {
            match policy[vb.var] {
            Policy::Randc => {
                let list = randc_lists[vb.var].as_deref().unwrap_or(&[]);
                match list.iter().find(|&&x| x >= vb.lo && x <= vb.hi && b.follow(f, level, vb.nb, (x - vb.lo) as u128) != ZERO) {
                    Some(&x) => (x - vb.lo) as u128,
                    None => return false,
                }
            }
            Policy::Dist(ci) => {
                let CKind::Dist { guard, items, .. } = &p.cons[ci].kind else { unreachable!() };
                let active = guard.as_ref().map_or(true, |g| matches!(g.eval3(asg), V::K(x) if x != 0));
                let mut segs: Vec<(i128, i128, f64)> = vec![];
                if active {
                    for it in items {
                        if let (V::K(a), V::K(c), V::K(w)) = (it.lo.eval3(asg), it.hi.eval3(asg), it.weight.eval3(asg)) {
                            if w > 0 && a <= c {
                                let wpv = if it.per_range { w as f64 / (c - a + 1) as f64 } else { w as f64 };
                                segs.push((a, c, wpv));
                            }
                        }
                    }
                }
                let mut cands: Vec<(u128, f64)> = vec![];
                for u in 0..size {
                    let x = vb.lo + u as i128;
                    let w: f64 = if active { segs.iter().filter(|s| s.0 <= x && x <= s.1).map(|s| s.2).sum() } else { 1.0 };
                    if w > 0.0 && b.follow(f, level, vb.nb, u) != ZERO {
                        cands.push((u, w));
                    }
                }
                let total: f64 = cands.iter().map(|c| c.1).sum();
                if cands.is_empty() {
                    return false;
                }
                let mut r = rng.f64() * total;
                let mut pick = cands.last().unwrap().0;
                for c in &cands {
                    if r < c.1 {
                        pick = c.0;
                        break;
                    }
                    r -= c.1;
                }
                pick
            }
            // solve-before: uniform over the values that still have a solution
            _ => {
                let end = level + vb.nb;
                let mut memo: HashMap<(Ref, u32), f64> = HashMap::new();
                let mut g = f;
                let mut u = 0u128;
                for l in level..end {
                    let (c0, c1) = if b.level(g) > l { (g, g) } else { (b.lo(g), b.hi(g)) };
                    let w0 = pcount(b, c0, l + 1, end, &mut memo);
                    let w1 = pcount(b, c1, l + 1, end, &mut memo);
                    if w0 + w1 == 0.0 {
                        return false;
                    }
                    let bit = rng.f64() * (w0 + w1) >= w0;
                    u = (u << 1) | bit as u128;
                    g = if bit { c1 } else { c0 };
                }
                u
            }
            }
        };
        f = b.follow(f, level, vb.nb, u);
        asg[vb.var] = Some(vb.lo + u as i128);
        level += vb.nb;
    }
    // everything else: jointly uniform counting walk
    let pw = |ch: Ref, l: u32| part.counts[ch as usize] * 2f64.powi((b.level(ch) - l - 1) as i32);
    for vb in &part.vars[part.ntop..] {
        let mut u = 0u128;
        for i in 0..vb.nb {
            let l = vb.first + i;
            let bit = if f == ONE || b.level(f) > l {
                rng.next_u64() & 1 == 1
            } else {
                let (w0, w1) = (pw(b.lo(f), l), pw(b.hi(f), l));
                let bit = rng.f64() * (w0 + w1) >= w0;
                f = if bit { b.hi(f) } else { b.lo(f) };
                bit
            };
            u = (u << 1) | bit as u128;
        }
        asg[vb.var] = Some(vb.lo + u as i128);
    }
    true
}

/// Number of distinct assignments of levels [l, end) from node f that keep a
/// solution alive (= size of the projection onto those levels).
fn pcount(b: &Bdd, f: Ref, l: u32, end: u32, memo: &mut HashMap<(Ref, u32), f64>) -> f64 {
    if f == ZERO {
        return 0.0;
    }
    if l == end {
        return 1.0;
    }
    if let Some(&c) = memo.get(&(f, l)) {
        return c;
    }
    let c = if b.level(f) > l {
        2.0 * pcount(b, f, l + 1, end, memo)
    } else {
        pcount(b, b.lo(f), l + 1, end, memo) + pcount(b, b.hi(f), l + 1, end, memo)
    };
    memo.insert((f, l), c);
    c
}
