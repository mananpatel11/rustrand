//! A small reduced ordered BDD package: unique table, ITE with a computed
//! table, a node limit (so the hybrid solver can give up cheaply), solution
//! counting, and walks used for exact uniform sampling.
//!
//! Node 0 is the constant 0, node 1 the constant 1. Variables are "levels"
//! 0..nlevels, level 0 at the top. Children are always created before their
//! parents, so node index order is a topological order (used by `counts`).

use std::collections::HashMap;

pub type Ref = u32;
pub const ZERO: Ref = 0;
pub const ONE: Ref = 1;

#[derive(Clone, Copy, Debug)]
struct Node {
    level: u32,
    lo: Ref,
    hi: Ref,
}

#[derive(Debug)]
pub struct Overflow;

#[derive(Clone, Debug)]
pub struct Bdd {
    nodes: Vec<Node>,
    unique: HashMap<(u32, Ref, Ref), Ref>,
    ite_cache: HashMap<(Ref, Ref, Ref), Ref>,
    pub nlevels: u32,
    limit: usize,
    deadline: Option<std::time::Instant>,
}

impl Bdd {
    pub fn new(nlevels: u32, limit: usize) -> Self {
        let term = |_| Node { level: nlevels, lo: 0, hi: 0 };
        Bdd { nodes: vec![term(0), term(1)], unique: HashMap::new(), ite_cache: HashMap::new(), nlevels, limit, deadline: None }
    }

    /// Give up (Overflow) if building runs past this instant.
    pub fn set_deadline(&mut self, d: std::time::Instant) {
        self.deadline = Some(d);
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn level(&self, f: Ref) -> u32 {
        self.nodes[f as usize].level
    }
    pub fn lo(&self, f: Ref) -> Ref {
        self.nodes[f as usize].lo
    }
    pub fn hi(&self, f: Ref) -> Ref {
        self.nodes[f as usize].hi
    }

    fn mk(&mut self, level: u32, lo: Ref, hi: Ref) -> Result<Ref, Overflow> {
        if lo == hi {
            return Ok(lo);
        }
        if let Some(&r) = self.unique.get(&(level, lo, hi)) {
            return Ok(r);
        }
        if self.nodes.len() >= self.limit {
            return Err(Overflow);
        }
        if self.nodes.len() & 0xffff == 0 {
            if let Some(d) = self.deadline {
                if std::time::Instant::now() > d {
                    return Err(Overflow);
                }
            }
        }
        let r = self.nodes.len() as Ref;
        self.nodes.push(Node { level, lo, hi });
        self.unique.insert((level, lo, hi), r);
        Ok(r)
    }

    /// The BDD of a single variable (level).
    pub fn var(&mut self, level: u32) -> Result<Ref, Overflow> {
        self.mk(level, ZERO, ONE)
    }

    fn cof(&self, f: Ref, level: u32) -> (Ref, Ref) {
        let n = self.nodes[f as usize];
        if n.level == level {
            (n.lo, n.hi)
        } else {
            (f, f)
        }
    }

    /// if f then g else h
    pub fn ite(&mut self, f: Ref, g: Ref, h: Ref) -> Result<Ref, Overflow> {
        if f == ONE {
            return Ok(g);
        }
        if f == ZERO {
            return Ok(h);
        }
        if g == h {
            return Ok(g);
        }
        if g == ONE && h == ZERO {
            return Ok(f);
        }
        if let Some(&r) = self.ite_cache.get(&(f, g, h)) {
            return Ok(r);
        }
        let top = self.level(f).min(self.level(g)).min(self.level(h));
        let (f0, f1) = self.cof(f, top);
        let (g0, g1) = self.cof(g, top);
        let (h0, h1) = self.cof(h, top);
        let lo = self.ite(f0, g0, h0)?;
        let hi = self.ite(f1, g1, h1)?;
        let r = self.mk(top, lo, hi)?;
        self.ite_cache.insert((f, g, h), r);
        Ok(r)
    }

    pub fn not(&mut self, f: Ref) -> Result<Ref, Overflow> {
        self.ite(f, ZERO, ONE)
    }
    pub fn and(&mut self, f: Ref, g: Ref) -> Result<Ref, Overflow> {
        self.ite(f, g, ZERO)
    }
    pub fn or(&mut self, f: Ref, g: Ref) -> Result<Ref, Overflow> {
        self.ite(f, ONE, g)
    }
    pub fn xor(&mut self, f: Ref, g: Ref) -> Result<Ref, Overflow> {
        let ng = self.not(g)?;
        self.ite(f, ng, g)
    }
    pub fn xnor(&mut self, f: Ref, g: Ref) -> Result<Ref, Overflow> {
        let ng = self.not(g)?;
        self.ite(f, g, ng)
    }

    /// Drop the operation cache and unique table once building is done:
    /// sampling only walks the node array.
    pub fn shrink_caches(&mut self) {
        self.ite_cache = HashMap::new();
        self.unique = HashMap::new();
        self.nodes.shrink_to_fit();
    }

    /// Number of satisfying assignments of levels [level(f), nlevels) for
    /// every node, indexed by node id.
    pub fn counts(&self) -> Vec<f64> {
        let mut c = vec![0.0; self.nodes.len()];
        c[ONE as usize] = 1.0;
        for i in 2..self.nodes.len() {
            let n = self.nodes[i];
            let w = |ch: Ref| c[ch as usize] * 2f64.powi((self.level(ch) - n.level - 1) as i32);
            c[i] = w(n.lo) + w(n.hi);
        }
        c
    }

    /// Follow the path for an `nb`-bit value (MSB first) placed at levels
    /// [level, level+nb), starting from node `f`. Returns the node reached.
    pub fn follow(&self, mut f: Ref, level: u32, nb: u32, u: u128) -> Ref {
        for i in 0..nb {
            let l = level + i;
            if self.level(f) != l {
                continue; // this bit is unconstrained here
            }
            let bit = (u >> (nb - 1 - i)) & 1 == 1;
            f = if bit { self.hi(f) } else { self.lo(f) };
            if f == ZERO {
                return ZERO;
            }
        }
        f
    }
}
