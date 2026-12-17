//! A constraint problem: random variables + constraints, built fresh for each
//! `randomize()` call (mirroring how an SV simulator collects the active
//! constraint blocks of an object at randomize time).

use crate::expr::{ops, Expr, SetItem};

#[derive(Clone, Debug)]
pub struct VarInfo {
    pub name: String,
    pub lo: i128,
    pub hi: i128,
    pub cyclic: bool,
    /// A non-random input (class state such as a non-rand field) with its
    /// current value. The BDD engine compiles constraints over the whole
    /// [lo, hi] range of such inputs once and plugs the value in at sampling
    /// time; the other engines simply treat it as fixed.
    pub state: Option<i128>,
}

/// One weighted item of a `dist` list.
#[derive(Clone, Debug)]
pub struct DistItem {
    pub lo: Expr,
    pub hi: Expr,
    pub weight: Expr,
    /// `:/` (weight divided across the range) vs `:=` (weight per value).
    pub per_range: bool,
}

impl DistItem {
    pub fn new(lo: Expr, hi: Expr, weight: Expr, per_range: bool) -> Self {
        DistItem { lo, hi, weight, per_range }
    }
}

#[derive(Clone, Debug)]
pub enum CKind {
    Hard(Expr),
    Soft(Expr),
    Dist {
        guard: Option<Expr>,
        var: usize,
        items: Vec<DistItem>,
    },
}

#[derive(Clone, Debug)]
pub struct Constraint {
    pub block: String,
    pub kind: CKind,
}

#[derive(Clone, Debug, Default)]
pub struct Problem {
    pub vars: Vec<VarInfo>,
    pub cons: Vec<Constraint>,
    /// (a, b) means `solve a before b`.
    pub before: Vec<(usize, usize)>,
    pub errors: Vec<String>,
}

fn guarded(g: &Option<Expr>, e: Expr) -> Expr {
    match g {
        None => e,
        Some(g) => ops::implies(g.clone(), e),
    }
}

impl Problem {
    pub fn new() -> Self {
        Self::default()
    }

    /// Declare a `rand` variable with domain [lo, hi].
    pub fn var(&mut self, name: impl Into<String>, lo: i128, hi: i128) -> Expr {
        self.vars.push(VarInfo { name: name.into(), lo, hi, cyclic: false, state: None });
        Expr::var(self.vars.len() - 1)
    }

    /// Declare a non-random state input with type range [lo, hi] and its
    /// current value.
    pub fn state_var(&mut self, name: impl Into<String>, lo: i128, hi: i128, value: i128) -> Expr {
        self.vars.push(VarInfo { name: name.into(), lo, hi, cyclic: false, state: Some(value) });
        Expr::var(self.vars.len() - 1)
    }

    /// Same problem with every state input pinned to its current value.
    pub(crate) fn with_state_fixed(&self) -> Problem {
        let mut q = self.clone();
        for v in &mut q.vars {
            if let Some(x) = v.state {
                v.lo = x;
                v.hi = x;
            }
        }
        q
    }

    /// Declare a `randc` variable with domain [lo, hi].
    pub fn var_cyclic(&mut self, name: impl Into<String>, lo: i128, hi: i128) -> Expr {
        self.vars.push(VarInfo { name: name.into(), lo, hi, cyclic: true, state: None });
        Expr::var(self.vars.len() - 1)
    }

    pub fn hard(&mut self, block: &str, guard: &Option<Expr>, e: Expr) {
        self.cons.push(Constraint { block: block.into(), kind: CKind::Hard(guarded(guard, e)) });
    }

    /// Soft constraints: later declarations have higher priority (IEEE 1800
    /// 18.5.13), inline `with` constraints rank above class constraints.
    pub fn soft(&mut self, block: &str, guard: &Option<Expr>, e: Expr) {
        self.cons.push(Constraint { block: block.into(), kind: CKind::Soft(guarded(guard, e)) });
    }

    /// `target dist { ... }` — membership is a hard constraint; the weights
    /// shape how the solver picks the target's value.
    pub fn dist(&mut self, block: &str, guard: &Option<Expr>, target: Expr, items: Vec<DistItem>) {
        let set: Vec<SetItem> = items
            .iter()
            .map(|d| SetItem::range(d.lo.clone(), d.hi.clone()))
            .collect();
        self.hard(block, guard, ops::inside(target.clone(), set));
        match target.var_index() {
            Some(v) => self.cons.push(Constraint {
                block: block.into(),
                kind: CKind::Dist { guard: guard.clone(), var: v, items },
            }),
            None => {
                // rand_mode(0) or a non-random expression: membership only.
            }
        }
    }

    /// `solve a, b before c, d;`
    pub fn solve_before(&mut self, lhs: &[Expr], rhs: &[Expr]) {
        for a in lhs {
            for b in rhs {
                if let (Some(x), Some(y)) = (a.var_index(), b.var_index()) {
                    self.before.push((x, y));
                } else if a.var_index().is_none() || b.var_index().is_none() {
                    // Non-random operand: nothing to order.
                }
            }
        }
    }

    pub fn var_name(&self, i: usize) -> &str {
        &self.vars[i].name
    }
}
