//! Constraint expression trees.
//!
//! Semantics note: expressions are evaluated over *mathematical* integers
//! (i128), not SystemVerilog's width-truncated vectors. So `a + b < 10` on two
//! 8-bit fields does NOT wrap around the way it does in SV (a classic SV
//! pitfall). Values are only truncated when written back to the Rust field,
//! and every rand field's domain is its Rust type's range, so the result
//! always fits.

use crate::domain::IntervalSet;
use std::fmt;
use std::rc::Rc;

#[derive(Clone)]
pub struct Expr(pub(crate) Rc<Node>);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    BitNot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

#[derive(Clone)]
pub enum SetItem {
    Val(Expr),
    Range(Expr, Expr),
}

impl SetItem {
    pub fn val(e: Expr) -> Self {
        SetItem::Val(e)
    }
    pub fn range(lo: Expr, hi: Expr) -> Self {
        SetItem::Range(lo, hi)
    }
}

pub(crate) enum Node {
    Const(i128),
    Var(usize),
    Un(UnOp, Expr),
    Bin(BinOp, Expr, Expr),
    Ite(Expr, Expr, Expr),
    Inside(Expr, Vec<SetItem>),
    /// An expression that cannot be evaluated (e.g. out-of-range array
    /// index). Any constraint that actually *needs* its value fails.
    Bad(String),
}

/// Three-valued evaluation result: known value, unknown (depends on an
/// unassigned variable), or evaluation error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum V {
    K(i128),
    U,
    E,
}

impl Expr {
    fn mk(n: Node) -> Expr {
        Expr(Rc::new(n))
    }
    pub fn konst(v: i128) -> Expr {
        Expr::mk(Node::Const(v))
    }
    pub(crate) fn var(i: usize) -> Expr {
        Expr::mk(Node::Var(i))
    }
    pub fn bad(msg: impl Into<String>) -> Expr {
        Expr::mk(Node::Bad(msg.into()))
    }
    pub fn as_const(&self) -> Option<i128> {
        match &*self.0 {
            Node::Const(v) => Some(*v),
            _ => None,
        }
    }
    /// If this expression is a bare random variable, its solver index.
    pub fn var_index(&self) -> Option<usize> {
        match &*self.0 {
            Node::Var(i) => Some(*i),
            _ => None,
        }
    }

    pub fn un(op: UnOp, a: Expr) -> Expr {
        if let Some(x) = a.as_const() {
            if let V::K(r) = un_eval(op, x) {
                return Expr::konst(r);
            }
        }
        Expr::mk(Node::Un(op, a))
    }

    pub fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
        match (a.as_const(), b.as_const()) {
            (Some(x), Some(y)) => {
                if let V::K(r) = bin_eval(op, x, y) {
                    return Expr::konst(r);
                }
            }
            // Simplify guards built from constant conditions (e.g. `if (i > 0)`
            // inside a foreach, where i is a loop constant). This is what makes
            // `data[i-1]` legal when guarded by `i > 0`.
            (Some(x), None) => match op {
                BinOp::Implies if x == 0 => return Expr::konst(1),
                BinOp::Implies => return b,
                BinOp::And if x == 0 => return Expr::konst(0),
                BinOp::And => return b,
                BinOp::Or if x != 0 => return Expr::konst(1),
                _ => {}
            },
            (None, Some(y)) => match op {
                BinOp::And if y == 0 => return Expr::konst(0),
                BinOp::Or if y != 0 => return Expr::konst(1),
                _ => {}
            },
            _ => {}
        }
        Expr::mk(Node::Bin(op, a, b))
    }

    pub fn ite(c: Expr, t: Expr, f: Expr) -> Expr {
        if let Some(x) = c.as_const() {
            return if x != 0 { t } else { f };
        }
        Expr::mk(Node::Ite(c, t, f))
    }

    pub fn inside(x: Expr, items: Vec<SetItem>) -> Expr {
        Expr::mk(Node::Inside(x, items))
    }

    /// Structural hash (used as the key of the per-object BDD cache).
    pub(crate) fn hash_into<H: std::hash::Hasher>(&self, h: &mut H) {
        use std::hash::Hash;
        match &*self.0 {
            Node::Const(v) => (0u8, *v).hash(h),
            Node::Var(i) => (1u8, *i).hash(h),
            Node::Bad(m) => (2u8, m).hash(h),
            Node::Un(op, a) => {
                (3u8, *op as u8).hash(h);
                a.hash_into(h);
            }
            Node::Bin(op, a, b) => {
                (4u8, *op as u8).hash(h);
                a.hash_into(h);
                b.hash_into(h);
            }
            Node::Ite(c, a, b) => {
                5u8.hash(h);
                c.hash_into(h);
                a.hash_into(h);
                b.hash_into(h);
            }
            Node::Inside(x, items) => {
                (6u8, items.len()).hash(h);
                x.hash_into(h);
                for it in items {
                    match it {
                        SetItem::Val(e) => {
                            7u8.hash(h);
                            e.hash_into(h);
                        }
                        SetItem::Range(a, b) => {
                            8u8.hash(h);
                            a.hash_into(h);
                            b.hash_into(h);
                        }
                    }
                }
            }
        }
    }

    /// Collect the (sorted, unique) random variables this expression reads.
    pub(crate) fn vars(&self) -> Vec<usize> {
        let mut out = vec![];
        self.collect_vars(&mut out);
        out.sort_unstable();
        out.dedup();
        out
    }
    fn collect_vars(&self, out: &mut Vec<usize>) {
        match &*self.0 {
            Node::Const(_) | Node::Bad(_) => {}
            Node::Var(i) => out.push(*i),
            Node::Un(_, a) => a.collect_vars(out),
            Node::Bin(_, a, b) => {
                a.collect_vars(out);
                b.collect_vars(out);
            }
            Node::Ite(c, a, b) => {
                c.collect_vars(out);
                a.collect_vars(out);
                b.collect_vars(out);
            }
            Node::Inside(x, items) => {
                x.collect_vars(out);
                for it in items {
                    match it {
                        SetItem::Val(e) => e.collect_vars(out),
                        SetItem::Range(a, b) => {
                            a.collect_vars(out);
                            b.collect_vars(out);
                        }
                    }
                }
            }
        }
    }

    /// Three-valued evaluation under a partial assignment.
    pub(crate) fn eval3(&self, asg: &[Option<i128>]) -> V {
        match &*self.0 {
            Node::Const(v) => V::K(*v),
            Node::Var(i) => match asg[*i] {
                Some(v) => V::K(v),
                None => V::U,
            },
            Node::Bad(_) => V::E,
            Node::Un(op, a) => match a.eval3(asg) {
                V::K(x) => un_eval(*op, x),
                o => o,
            },
            Node::Bin(op, a, b) => {
                match op {
                    // Logical operators short-circuit; "unknown" wins over
                    // "error" so we never prune a branch that could still
                    // become true once more variables are assigned.
                    BinOp::And => {
                        let x = a.eval3(asg);
                        if x == V::K(0) {
                            return V::K(0);
                        }
                        let y = b.eval3(asg);
                        if y == V::K(0) {
                            return V::K(0);
                        }
                        return match (x, y) {
                            (V::U, _) | (_, V::U) => V::U,
                            (V::E, _) | (_, V::E) => V::E,
                            _ => V::K(1),
                        };
                    }
                    BinOp::Or => {
                        let x = a.eval3(asg);
                        if matches!(x, V::K(v) if v != 0) {
                            return V::K(1);
                        }
                        let y = b.eval3(asg);
                        if matches!(y, V::K(v) if v != 0) {
                            return V::K(1);
                        }
                        return match (x, y) {
                            (V::U, _) | (_, V::U) => V::U,
                            (V::E, _) | (_, V::E) => V::E,
                            _ => V::K(0),
                        };
                    }
                    BinOp::Implies => {
                        let x = a.eval3(asg);
                        if x == V::K(0) {
                            return V::K(1);
                        }
                        let y = b.eval3(asg);
                        if matches!(y, V::K(v) if v != 0) {
                            return V::K(1);
                        }
                        return match (x, y) {
                            (V::U, _) | (_, V::U) => V::U,
                            (V::E, _) | (_, V::E) => V::E,
                            _ => V::K(0),
                        };
                    }
                    BinOp::Mul => {
                        let x = a.eval3(asg);
                        let y = b.eval3(asg);
                        if x == V::K(0) || y == V::K(0) {
                            return V::K(0);
                        }
                        return match (x, y) {
                            (V::K(p), V::K(q)) => bin_eval(*op, p, q),
                            (V::E, _) | (_, V::E) => V::E,
                            _ => V::U,
                        };
                    }
                    _ => {}
                }
                match (a.eval3(asg), b.eval3(asg)) {
                    (V::K(x), V::K(y)) => bin_eval(*op, x, y),
                    (V::E, _) | (_, V::E) => V::E,
                    _ => V::U,
                }
            }
            Node::Ite(c, t, f) => match c.eval3(asg) {
                V::K(0) => f.eval3(asg),
                V::K(_) => t.eval3(asg),
                V::E => V::E,
                V::U => {
                    let (x, y) = (t.eval3(asg), f.eval3(asg));
                    if x == y && matches!(x, V::K(_)) {
                        x
                    } else {
                        V::U
                    }
                }
            },
            Node::Inside(x, items) => {
                let xv = match x.eval3(asg) {
                    V::K(v) => v,
                    o => return o,
                };
                let mut unknown = false;
                for it in items {
                    match it {
                        SetItem::Val(e) => match e.eval3(asg) {
                            V::K(v) if v == xv => return V::K(1),
                            V::K(_) => {}
                            V::U => unknown = true,
                            V::E => return V::E,
                        },
                        SetItem::Range(a, b) => match (a.eval3(asg), b.eval3(asg)) {
                            (V::K(lo), V::K(hi)) => {
                                if lo <= xv && xv <= hi {
                                    return V::K(1);
                                }
                            }
                            (V::E, _) | (_, V::E) => return V::E,
                            _ => unknown = true,
                        },
                    }
                }
                if unknown {
                    V::U
                } else {
                    V::K(0)
                }
            }
        }
    }

    /// If `self` == `v + k` for some known k under `asg`, return k.
    fn affine_in(&self, v: usize, asg: &[Option<i128>]) -> Option<i128> {
        match &*self.0 {
            Node::Var(i) if *i == v => Some(0),
            Node::Bin(BinOp::Add, a, b) => {
                if let (Some(k), V::K(c)) = (a.affine_in(v, asg), b.eval3(asg)) {
                    return k.checked_add(c);
                }
                if let (V::K(c), Some(k)) = (a.eval3(asg), b.affine_in(v, asg)) {
                    return k.checked_add(c);
                }
                None
            }
            Node::Bin(BinOp::Sub, a, b) => {
                if let (Some(k), V::K(c)) = (a.affine_in(v, asg), b.eval3(asg)) {
                    return k.checked_sub(c);
                }
                None
            }
            _ => None,
        }
    }

    /// Return a *superset* of the values of variable `v` (within [lo, hi])
    /// for which this constraint can be true, given the partial assignment.
    /// `None` means "no information".
    pub(crate) fn narrow(&self, v: usize, lo: i128, hi: i128, asg: &[Option<i128>]) -> Option<IntervalSet> {
        match &*self.0 {
            Node::Const(0) => Some(IntervalSet::empty()),
            Node::Bin(BinOp::And, a, b) => {
                match (a.narrow(v, lo, hi, asg), b.narrow(v, lo, hi, asg)) {
                    (Some(x), Some(y)) => Some(x.intersect(&y)),
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    _ => None,
                }
            }
            Node::Bin(BinOp::Or, a, b) => {
                if a.eval3(asg) == V::K(0) {
                    return b.narrow(v, lo, hi, asg);
                }
                if b.eval3(asg) == V::K(0) {
                    return a.narrow(v, lo, hi, asg);
                }
                match (a.narrow(v, lo, hi, asg), b.narrow(v, lo, hi, asg)) {
                    (Some(x), Some(y)) => Some(x.union(&y)),
                    _ => None,
                }
            }
            Node::Bin(BinOp::Implies, a, b) => match a.eval3(asg) {
                V::K(x) if x != 0 => b.narrow(v, lo, hi, asg),
                _ => None,
            },
            Node::Ite(c, t, f) => match c.eval3(asg) {
                V::K(0) => f.narrow(v, lo, hi, asg),
                V::K(_) => t.narrow(v, lo, hi, asg),
                _ => None,
            },
            Node::Un(UnOp::Not, x) => {
                // Only invert when the inner narrowing is *exact*.
                match &*x.0 {
                    Node::Inside(..) | Node::Bin(BinOp::Eq, ..) => {
                        x.exact_set(v, lo, hi, asg).map(|s| s.complement(lo, hi))
                    }
                    _ => None,
                }
            }
            Node::Bin(_, _, _) | Node::Inside(..) => self.exact_set(v, lo, hi, asg),
            _ => None,
        }
    }

    /// Exact satisfying set for simple affine comparisons / inside; None if
    /// the shape is not recognised.
    fn exact_set(&self, v: usize, lo: i128, hi: i128, asg: &[Option<i128>]) -> Option<IntervalSet> {
        match &*self.0 {
            Node::Bin(op, l, r) if is_cmp(*op) => {
                let (k, c, op) = if let (Some(k), V::K(c)) = (l.affine_in(v, asg), r.eval3(asg)) {
                    (k, c, *op)
                } else if let (V::K(c), Some(k)) = (l.eval3(asg), r.affine_in(v, asg)) {
                    (k, c, flip(*op))
                } else {
                    return None;
                };
                let t = c.checked_sub(k)?; // v OP t
                let s = match op {
                    BinOp::Eq => IntervalSet::point(t),
                    BinOp::Ne => IntervalSet::point(t).complement(lo, hi),
                    BinOp::Lt => IntervalSet::range(lo, t.saturating_sub(1)),
                    BinOp::Le => IntervalSet::range(lo, t),
                    BinOp::Gt => IntervalSet::range(t.saturating_add(1), hi),
                    BinOp::Ge => IntervalSet::range(t, hi),
                    _ => unreachable!(),
                };
                Some(s.intersect(&IntervalSet::range(lo, hi)))
            }
            Node::Inside(x, items) => {
                let k = x.affine_in(v, asg)?;
                let mut r = vec![];
                for it in items {
                    match it {
                        SetItem::Val(e) => match e.eval3(asg) {
                            V::K(c) => {
                                let t = c.checked_sub(k)?;
                                r.push((t, t))
                            }
                            _ => return None,
                        },
                        SetItem::Range(a, b) => match (a.eval3(asg), b.eval3(asg)) {
                            (V::K(p), V::K(q)) => r.push((p.checked_sub(k)?, q.checked_sub(k)?)),
                            _ => return None,
                        },
                    }
                }
                Some(IntervalSet::from_ranges(r).intersect(&IntervalSet::range(lo, hi)))
            }
            _ => None,
        }
    }
}

fn is_cmp(op: BinOp) -> bool {
    matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
}

fn flip(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        o => o,
    }
}

fn b2i(b: bool) -> i128 {
    b as i128
}

pub(crate) fn un_eval(op: UnOp, x: i128) -> V {
    match op {
        UnOp::Neg => x.checked_neg().map(V::K).unwrap_or(V::E),
        UnOp::Not => V::K(b2i(x == 0)),
        UnOp::BitNot => V::K(!x),
    }
}

pub(crate) fn bin_eval(op: BinOp, x: i128, y: i128) -> V {
    let r = match op {
        BinOp::Add => x.checked_add(y),
        BinOp::Sub => x.checked_sub(y),
        BinOp::Mul => x.checked_mul(y),
        BinOp::Div => x.checked_div(y),
        BinOp::Mod => x.checked_rem(y),
        BinOp::Shl => {
            if (0..127).contains(&y) {
                x.checked_shl(y as u32)
            } else {
                None
            }
        }
        BinOp::Shr => {
            if y >= 0 {
                Some(if y >= 127 { if x < 0 { -1 } else { 0 } } else { x >> y })
            } else {
                None
            }
        }
        BinOp::BitAnd => Some(x & y),
        BinOp::BitOr => Some(x | y),
        BinOp::BitXor => Some(x ^ y),
        BinOp::Eq => Some(b2i(x == y)),
        BinOp::Ne => Some(b2i(x != y)),
        BinOp::Lt => Some(b2i(x < y)),
        BinOp::Le => Some(b2i(x <= y)),
        BinOp::Gt => Some(b2i(x > y)),
        BinOp::Ge => Some(b2i(x >= y)),
        BinOp::And => Some(b2i(x != 0 && y != 0)),
        BinOp::Or => Some(b2i(x != 0 || y != 0)),
        BinOp::Implies => Some(b2i(x == 0 || y != 0)),
    };
    r.map(V::K).unwrap_or(V::E)
}

impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &*self.0 {
            Node::Const(v) => write!(f, "{v}"),
            Node::Var(i) => write!(f, "v{i}"),
            Node::Bad(m) => write!(f, "<bad: {m}>"),
            Node::Un(op, a) => write!(f, "{op:?}({a:?})"),
            Node::Bin(op, a, b) => write!(f, "({a:?} {op:?} {b:?})"),
            Node::Ite(c, a, b) => write!(f, "({c:?} ? {a:?} : {b:?})"),
            Node::Inside(x, items) => {
                write!(f, "({x:?} inside {{")?;
                for it in items {
                    match it {
                        SetItem::Val(e) => write!(f, "{e:?},")?,
                        SetItem::Range(a, b) => write!(f, "[{a:?}:{b:?}],")?,
                    }
                }
                write!(f, "}})")
            }
        }
    }
}

/// Operator constructors used by the `randclass!` / `randomize_with!` macros
/// (and usable directly for a builder-style API).
pub mod ops {
    use super::*;
    macro_rules! bin {
        ($($name:ident => $op:ident),* $(,)?) => {
            $(#[inline] pub fn $name(a: Expr, b: Expr) -> Expr { Expr::bin(BinOp::$op, a, b) })*
        };
    }
    bin! {
        add => Add, sub => Sub, mul => Mul, div => Div, rem => Mod,
        shl => Shl, shr => Shr, bitand => BitAnd, bitor => BitOr, bitxor => BitXor,
        eq => Eq, ne => Ne, lt => Lt, le => Le, gt => Gt, ge => Ge,
        and => And, or => Or, implies => Implies,
    }
    pub fn not(a: Expr) -> Expr {
        Expr::un(UnOp::Not, a)
    }
    pub fn neg(a: Expr) -> Expr {
        Expr::un(UnOp::Neg, a)
    }
    pub fn bitnot(a: Expr) -> Expr {
        Expr::un(UnOp::BitNot, a)
    }
    pub fn ite(c: Expr, t: Expr, f: Expr) -> Expr {
        Expr::ite(c, t, f)
    }
    pub fn inside(x: Expr, items: Vec<SetItem>) -> Expr {
        Expr::inside(x, items)
    }
}

/// Anything that can stand in for a list of expressions: a scalar rand field
/// (one element) or a fixed-size array field (N elements).
pub trait ExprList {
    fn exprs(&self) -> Vec<Expr>;
}
impl ExprList for Expr {
    fn exprs(&self) -> Vec<Expr> {
        vec![self.clone()]
    }
}
impl ExprList for Vec<Expr> {
    fn exprs(&self) -> Vec<Expr> {
        self.clone()
    }
}

/// Use a field in scalar position.
pub trait AsExpr {
    fn as_expr(&self) -> Expr;
}
impl AsExpr for Expr {
    fn as_expr(&self) -> Expr {
        self.clone()
    }
}
impl AsExpr for Vec<Expr> {
    fn as_expr(&self) -> Expr {
        Expr::bad("array field used where a scalar was expected")
    }
}

/// `arr[i]` with a constant index; out of range yields a `Bad` expression,
/// which only matters if a constraint actually needs it (so guarded uses like
/// `if (i > 0) arr[i-1] < arr[i]` are fine).
pub fn index(arr: &Vec<Expr>, i: i128) -> Expr {
    if i >= 0 && (i as usize) < arr.len() {
        arr[i as usize].clone()
    } else {
        Expr::bad(format!("index {i} out of range 0..{}", arr.len()))
    }
}

/// `arr.sum()`
pub fn sum(arr: &Vec<Expr>) -> Expr {
    let mut it = arr.iter();
    match it.next() {
        None => Expr::konst(0),
        Some(first) => it.fold(first.clone(), |acc, e| ops::add(acc, e.clone())),
    }
}

/// `unique { ... }`: all pairwise distinct.
pub fn unique(items: Vec<Expr>) -> Expr {
    let mut acc = Expr::konst(1);
    for i in 0..items.len() {
        for j in (i + 1)..items.len() {
            acc = ops::and(acc, ops::ne(items[i].clone(), items[j].clone()));
        }
    }
    acc
}

/// Combine an (optional) enclosing guard with a new condition.
pub fn guard_and(g: &Option<Expr>, c: Expr) -> Option<Expr> {
    Some(match g {
        None => c,
        Some(g) => ops::and(g.clone(), c),
    })
}
