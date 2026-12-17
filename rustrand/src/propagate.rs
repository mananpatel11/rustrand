//! Interval bounds propagation (an HC4-revise style pass).
//!
//! Plain backtracking only notices `data.sum() < 400` is violated once every
//! element is assigned. Propagating min/max bounds through `+ - *const` and
//! comparisons lets the search prune early: after assigning a few elements,
//! the remaining ones get their upper bounds tightened.
//!
//! Every narrowing here is *sound* (never removes a value that is part of a
//! solution), so it does not change the solution set or the distribution, it
//! only saves work.

use crate::expr::{BinOp, Expr, Node, SetItem, UnOp, V};

pub(crate) type Iv = (i128, i128);
const NEG: i128 = i128::MIN / 4;
const POS: i128 = i128::MAX / 4;

fn clamp(x: i128) -> i128 {
    x.clamp(NEG, POS)
}

pub(crate) struct Prop<'a> {
    pub asg: &'a [Option<i128>],
    pub bounds: &'a mut Vec<Iv>,
    pub changed: bool,
}

pub(crate) struct Empty;

impl<'a> Prop<'a> {
    fn fwd(&self, e: &Expr) -> Option<Iv> {
        Some(match &*e.0 {
            Node::Const(c) => (*c, *c),
            Node::Var(v) => match self.asg[*v] {
                Some(x) => (x, x),
                None => self.bounds[*v],
            },
            Node::Un(UnOp::Neg, a) => {
                let (lo, hi) = self.fwd(a)?;
                (clamp(-hi), clamp(-lo))
            }
            Node::Bin(BinOp::Add, a, b) => {
                let (al, ah) = self.fwd(a)?;
                let (bl, bh) = self.fwd(b)?;
                (clamp(al + bl), clamp(ah + bh))
            }
            Node::Bin(BinOp::Sub, a, b) => {
                let (al, ah) = self.fwd(a)?;
                let (bl, bh) = self.fwd(b)?;
                (clamp(al - bh), clamp(ah - bl))
            }
            Node::Bin(BinOp::Mul, a, b) => {
                let (al, ah) = self.fwd(a)?;
                let (bl, bh) = self.fwd(b)?;
                let ps = [al.saturating_mul(bl), al.saturating_mul(bh), ah.saturating_mul(bl), ah.saturating_mul(bh)];
                (clamp(*ps.iter().min().unwrap()), clamp(*ps.iter().max().unwrap()))
            }
            Node::Ite(c, t, f) => match c.eval3(self.asg) {
                V::K(0) => self.fwd(f)?,
                V::K(_) => self.fwd(t)?,
                _ => {
                    let (a, b) = (self.fwd(t)?, self.fwd(f)?);
                    (a.0.min(b.0), a.1.max(b.1))
                }
            },
            _ => return None,
        })
    }

    fn back(&mut self, e: &Expr, t: Iv) -> Result<(), Empty> {
        if t.0 > t.1 {
            return Err(Empty);
        }
        match &*e.0 {
            Node::Const(c) => {
                if *c < t.0 || *c > t.1 {
                    return Err(Empty);
                }
            }
            Node::Var(v) => {
                if let Some(x) = self.asg[*v] {
                    if x < t.0 || x > t.1 {
                        return Err(Empty);
                    }
                    return Ok(());
                }
                let (lo, hi) = self.bounds[*v];
                let (nl, nh) = (lo.max(t.0), hi.min(t.1));
                if nl > nh {
                    return Err(Empty);
                }
                if (nl, nh) != (lo, hi) {
                    self.bounds[*v] = (nl, nh);
                    self.changed = true;
                }
            }
            Node::Un(UnOp::Neg, a) => self.back(a, (clamp(-t.1), clamp(-t.0)))?,
            Node::Bin(BinOp::Add, a, b) => {
                let (Some(ia), Some(ib)) = (self.fwd(a), self.fwd(b)) else { return Ok(()) };
                self.back(a, (clamp(t.0 - ib.1), clamp(t.1 - ib.0)))?;
                let ia2 = self.fwd(a).unwrap_or(ia);
                self.back(b, (clamp(t.0 - ia2.1), clamp(t.1 - ia2.0)))?;
            }
            Node::Bin(BinOp::Sub, a, b) => {
                let (Some(ia), Some(ib)) = (self.fwd(a), self.fwd(b)) else { return Ok(()) };
                self.back(a, (clamp(t.0 + ib.0), clamp(t.1 + ib.1)))?;
                let ia2 = self.fwd(a).unwrap_or(ia);
                self.back(b, (clamp(ia2.0 - t.1), clamp(ia2.1 - t.0)))?;
            }
            Node::Bin(BinOp::Mul, a, b) => {
                // only a * k / k * a with constant k > 0
                let (x, k) = match (a.as_const(), b.as_const()) {
                    (None, Some(k)) => (a, k),
                    (Some(k), None) => (b, k),
                    _ => return Ok(()),
                };
                if k > 0 {
                    let lo = div_ceil(t.0, k);
                    let hi = div_floor(t.1, k);
                    self.back(x, (lo, hi))?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Narrow bounds so that `e` can be true.
    pub fn revise(&mut self, e: &Expr) -> Result<(), Empty> {
        match &*e.0 {
            Node::Const(0) => Err(Empty),
            Node::Bin(BinOp::And, a, b) => {
                self.revise(a)?;
                self.revise(b)
            }
            Node::Bin(BinOp::Implies, a, b) => match a.eval3(self.asg) {
                V::K(x) if x != 0 => self.revise(b),
                _ => Ok(()),
            },
            Node::Ite(c, t, f) => match c.eval3(self.asg) {
                V::K(0) => self.revise(f),
                V::K(_) => self.revise(t),
                _ => Ok(()),
            },
            Node::Bin(op, l, r)
                if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne) =>
            {
                let (Some(il), Some(ir)) = (self.fwd(l), self.fwd(r)) else { return Ok(()) };
                match op {
                    BinOp::Lt => {
                        self.back(l, (NEG, clamp(ir.1 - 1)))?;
                        self.back(r, (clamp(il.0 + 1), POS))?;
                    }
                    BinOp::Le => {
                        self.back(l, (NEG, ir.1))?;
                        self.back(r, (il.0, POS))?;
                    }
                    BinOp::Gt => {
                        self.back(l, (clamp(ir.0 + 1), POS))?;
                        self.back(r, (NEG, clamp(il.1 - 1)))?;
                    }
                    BinOp::Ge => {
                        self.back(l, (ir.0, POS))?;
                        self.back(r, (NEG, il.1))?;
                    }
                    BinOp::Eq => {
                        self.back(l, ir)?;
                        let il2 = self.fwd(l).unwrap_or(il);
                        self.back(r, il2)?;
                    }
                    BinOp::Ne => {
                        if il.0 == il.1 && ir.0 == ir.1 && il.0 == ir.0 {
                            return Err(Empty);
                        }
                    }
                    _ => {}
                }
                Ok(())
            }
            Node::Inside(x, items) => {
                let mut lo = POS;
                let mut hi = NEG;
                for it in items {
                    let (a, b) = match it {
                        SetItem::Val(e) => match e.eval3(self.asg) {
                            V::K(c) => (c, c),
                            _ => return Ok(()),
                        },
                        SetItem::Range(a, b) => match (a.eval3(self.asg), b.eval3(self.asg)) {
                            (V::K(a), V::K(b)) => (a, b),
                            _ => return Ok(()),
                        },
                    };
                    if a <= b {
                        lo = lo.min(a);
                        hi = hi.max(b);
                    }
                }
                self.back(x, (lo, hi))
            }
            _ => Ok(()),
        }
    }
}

fn div_floor(a: i128, b: i128) -> i128 {
    let d = a / b;
    if (a % b != 0) && ((a < 0) != (b < 0)) {
        d - 1
    } else {
        d
    }
}
fn div_ceil(a: i128, b: i128) -> i128 {
    let d = a / b;
    if (a % b != 0) && ((a < 0) == (b < 0)) {
        d + 1
    } else {
        d
    }
}

/// Run revise over all constraints to a fixpoint (bounded iterations).
pub(crate) fn propagate(exprs: &[Expr], asg: &[Option<i128>], bounds: &mut Vec<Iv>) -> bool {
    for _ in 0..32 {
        let mut p = Prop { asg, bounds, changed: false };
        for e in exprs {
            if p.revise(e).is_err() {
                return false;
            }
        }
        if !p.changed {
            return true;
        }
    }
    true
}
