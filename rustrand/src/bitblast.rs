//! Expr → BDD translation ("bit-blasting").
//!
//! rustrand constraints use mathematical integers. Each sub-expression gets a
//! two's-complement bit-vector whose width is computed from its value range
//! (derived from the variable domains), so arithmetic never wraps and the BDD
//! encodes exactly the same relation as the search engine evaluates.
//!
//! Unsupported (reported, so the hybrid solver falls back to another engine):
//! variable shift amounts, division / modulo by anything other than a positive
//! power of two on a non-negative operand, widths beyond 96 bits, and `Bad`.

use crate::bdd::{Bdd, Overflow, Ref, ONE, ZERO};
use crate::expr::{BinOp, Expr, Node, SetItem, UnOp};

#[derive(Debug)]
pub enum BlastErr {
    Overflow,
    Unsupported(#[allow(dead_code)] String),
}
impl From<Overflow> for BlastErr {
    fn from(_: Overflow) -> Self {
        BlastErr::Overflow
    }
}
type R<T> = Result<T, BlastErr>;

fn unsup<T>(m: impl Into<String>) -> R<T> {
    Err(BlastErr::Unsupported(m.into()))
}

const MAX_W: u32 = 96;

/// Where a variable's bits live: value = lo + u, u has `nb` bits at levels
/// [first, first+nb), MSB first.
#[derive(Clone, Copy, Debug)]
pub struct VarBits {
    pub var: usize,
    pub first: u32,
    pub nb: u32,
    pub lo: i128,
    pub hi: i128,
}

/// Bits needed to hold `n` distinct values (0 for a single value).
pub fn bits_for_size(n: u128) -> u32 {
    if n <= 1 {
        0
    } else {
        128 - (n - 1).leading_zeros()
    }
}

/// Smallest two's-complement width holding [lo, hi].
fn width_for(lo: i128, hi: i128) -> u32 {
    let mut w = 1;
    while w < 127 {
        let min = -(1i128 << (w - 1));
        let max = (1i128 << (w - 1)) - 1;
        if lo >= min && hi <= max {
            return w;
        }
        w += 1;
    }
    127
}

/// A symbolic integer: two's complement bits (LSB first) and a value range.
#[derive(Clone)]
struct Sym {
    bits: Vec<Ref>,
    lo: i128,
    hi: i128,
}

pub struct Blaster<'a> {
    pub bdd: &'a mut Bdd,
    pub vars: &'a [Option<VarBits>],
}

impl<'a> Blaster<'a> {
    fn ext(&self, s: &Sym, w: u32) -> Vec<Ref> {
        let mut b = s.bits.clone();
        let sign = *b.last().unwrap_or(&ZERO);
        while (b.len() as u32) < w {
            b.push(sign);
        }
        b.truncate(w as usize);
        b
    }

    fn konst(v: i128) -> Sym {
        let w = width_for(v, v);
        Sym { bits: (0..w).map(|i| if (v >> i) & 1 == 1 { ONE } else { ZERO }).collect(), lo: v, hi: v }
    }

    fn boolean(b: Ref) -> Sym {
        Sym { bits: vec![b, ZERO], lo: 0, hi: 1 }
    }

    fn check_w(lo: i128, hi: i128) -> R<u32> {
        let w = width_for(lo, hi);
        if w > MAX_W {
            return unsup(format!("needs {w}-bit arithmetic"));
        }
        Ok(w)
    }

    fn add_bits(&mut self, a: &[Ref], b: &[Ref], cin: Ref) -> R<Vec<Ref>> {
        let mut c = cin;
        let mut out = Vec::with_capacity(a.len());
        for i in 0..a.len() {
            let ab = self.bdd.xor(a[i], b[i])?;
            out.push(self.bdd.xor(ab, c)?);
            // carry = majority(a, b, c)
            let or = self.bdd.or(b[i], c)?;
            let and = self.bdd.and(b[i], c)?;
            c = self.bdd.ite(a[i], or, and)?;
        }
        Ok(out)
    }

    fn not_bits(&mut self, a: &[Ref]) -> R<Vec<Ref>> {
        a.iter().map(|&x| self.bdd.not(x).map_err(BlastErr::from)).collect()
    }

    fn sub_bits(&mut self, a: &[Ref], b: &[Ref]) -> R<Vec<Ref>> {
        let nb = self.not_bits(b)?;
        self.add_bits(a, &nb, ONE)
    }

    pub fn truth_of(&mut self, e: &Expr) -> R<Ref> {
        let s = self.blast(e)?;
        self.truth(&s)
    }

    fn truth(&mut self, s: &Sym) -> R<Ref> {
        if s.lo > 0 || s.hi < 0 {
            return Ok(ONE);
        }
        if s.lo == 0 && s.hi == 0 {
            return Ok(ZERO);
        }
        let mut t = ZERO;
        for &b in &s.bits {
            t = self.bdd.or(t, b)?;
        }
        Ok(t)
    }

    fn lt(&mut self, a: &Sym, b: &Sym) -> R<Ref> {
        if a.hi < b.lo {
            return Ok(ONE);
        }
        if a.lo >= b.hi {
            return Ok(ZERO);
        }
        let w = (a.bits.len().max(b.bits.len()) + 1) as u32;
        let (x, y) = (self.ext(a, w), self.ext(b, w));
        let d = self.sub_bits(&x, &y)?;
        Ok(*d.last().unwrap())
    }

    fn eq(&mut self, a: &Sym, b: &Sym) -> R<Ref> {
        if a.hi < b.lo || b.hi < a.lo {
            return Ok(ZERO);
        }
        let w = a.bits.len().max(b.bits.len()) as u32;
        let (x, y) = (self.ext(a, w), self.ext(b, w));
        let mut r = ONE;
        for i in 0..w as usize {
            let q = self.bdd.xnor(x[i], y[i])?;
            r = self.bdd.and(r, q)?;
            if r == ZERO {
                break;
            }
        }
        Ok(r)
    }

    fn mul(&mut self, a: &Sym, b: &Sym) -> R<Sym> {
        let c = [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi];
        let (lo, hi) = (*c.iter().min().unwrap(), *c.iter().max().unwrap());
        let w = Self::check_w(lo, hi)?;
        // put the constant (if any) on the right: shift-add over its set bits
        let (x, y) = if a.lo == a.hi { (b, a) } else { (a, b) };
        let xb = self.ext(x, w);
        let yb = self.ext(y, w);
        let mut acc: Vec<Ref> = vec![ZERO; w as usize];
        for i in 0..w as usize {
            if yb[i] == ZERO {
                continue;
            }
            let mut pp = vec![ZERO; w as usize];
            for j in 0..(w as usize - i) {
                pp[i + j] = self.bdd.and(xb[j], yb[i])?;
            }
            acc = self.add_bits(&acc, &pp, ZERO)?;
        }
        Ok(Sym { bits: acc, lo, hi })
    }

    fn blast(&mut self, e: &Expr) -> R<Sym> {
        Ok(match &*e.0 {
            Node::Const(v) => Self::konst(*v),
            Node::Bad(m) => return unsup(format!("invalid expression ({m})")),
            Node::Var(v) => {
                let Some(vb) = self.vars.get(*v).copied().flatten() else {
                    return unsup("variable outside partition");
                };
                if vb.nb == 0 {
                    return Ok(Self::konst(vb.lo));
                }
                let mut bits: Vec<Ref> = Vec::with_capacity(vb.nb as usize + 1);
                for j in 0..vb.nb {
                    bits.push(self.bdd.var(vb.first + vb.nb - 1 - j)?);
                }
                bits.push(ZERO); // u is non-negative
                let u = Sym { bits, lo: 0, hi: vb.hi - vb.lo };
                if vb.lo == 0 {
                    u
                } else {
                    let w = Self::check_w(vb.lo, vb.hi)?.max(u.bits.len() as u32 + 1);
                    let k = Self::konst(vb.lo);
                    let (x, y) = (self.ext(&u, w), self.ext(&k, w));
                    Sym { bits: self.add_bits(&x, &y, ZERO)?, lo: vb.lo, hi: vb.hi }
                }
            }
            Node::Un(op, a) => {
                let s = self.blast(a)?;
                match op {
                    UnOp::Not => {
                        let t = self.truth(&s)?;
                        Self::boolean(self.bdd.not(t)?)
                    }
                    UnOp::Neg => {
                        let (lo, hi) = (-s.hi, -s.lo);
                        let w = Self::check_w(lo, hi)?.max(s.bits.len() as u32 + 1);
                        let z = vec![ZERO; w as usize];
                        let x = self.ext(&s, w);
                        Sym { bits: self.sub_bits(&z, &x)?, lo, hi }
                    }
                    UnOp::BitNot => Sym { bits: self.not_bits(&s.bits)?, lo: -s.hi - 1, hi: -s.lo - 1 },
                }
            }
            Node::Ite(c, t, f) => {
                let cs = self.blast(c)?;
                let cb = self.truth(&cs)?;
                let (a, b) = (self.blast(t)?, self.blast(f)?);
                let w = a.bits.len().max(b.bits.len()) as u32;
                let (x, y) = (self.ext(&a, w), self.ext(&b, w));
                let mut bits = vec![];
                for i in 0..w as usize {
                    bits.push(self.bdd.ite(cb, x[i], y[i])?);
                }
                Sym { bits, lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) }
            }
            Node::Inside(x, items) => {
                let xs = self.blast(x)?;
                let mut r = ZERO;
                for it in items {
                    let t = match it {
                        SetItem::Val(v) => {
                            let vs = self.blast(v)?;
                            self.eq(&xs, &vs)?
                        }
                        SetItem::Range(a, b) => {
                            let (as_, bs) = (self.blast(a)?, self.blast(b)?);
                            let below = self.lt(&xs, &as_)?;
                            let above = self.lt(&bs, &xs)?;
                            let out = self.bdd.or(below, above)?;
                            self.bdd.not(out)?
                        }
                    };
                    r = self.bdd.or(r, t)?;
                    if r == ONE {
                        break;
                    }
                }
                Self::boolean(r)
            }
            Node::Bin(op, a, b) => {
                // logical operators work on truth values
                if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
                    let ta = self.truth_of(a)?;
                    if (*op == BinOp::And && ta == ZERO) || (*op == BinOp::Or && ta == ONE) {
                        return Ok(Self::boolean(ta));
                    }
                    if *op == BinOp::Implies && ta == ZERO {
                        return Ok(Self::boolean(ONE));
                    }
                    let tb = self.truth_of(b)?;
                    let r = match op {
                        BinOp::And => self.bdd.and(ta, tb)?,
                        BinOp::Or => self.bdd.or(ta, tb)?,
                        _ => {
                            let na = self.bdd.not(ta)?;
                            self.bdd.or(na, tb)?
                        }
                    };
                    return Ok(Self::boolean(r));
                }
                let (x, y) = (self.blast(a)?, self.blast(b)?);
                match op {
                    BinOp::Eq => Self::boolean(self.eq(&x, &y)?),
                    BinOp::Ne => {
                        let q = self.eq(&x, &y)?;
                        Self::boolean(self.bdd.not(q)?)
                    }
                    BinOp::Lt => Self::boolean(self.lt(&x, &y)?),
                    BinOp::Gt => Self::boolean(self.lt(&y, &x)?),
                    BinOp::Le => {
                        let q = self.lt(&y, &x)?;
                        Self::boolean(self.bdd.not(q)?)
                    }
                    BinOp::Ge => {
                        let q = self.lt(&x, &y)?;
                        Self::boolean(self.bdd.not(q)?)
                    }
                    BinOp::Add | BinOp::Sub => {
                        let (lo, hi) = if *op == BinOp::Add {
                            (x.lo + y.lo, x.hi + y.hi)
                        } else {
                            (x.lo - y.hi, x.hi - y.lo)
                        };
                        let w = Self::check_w(lo, hi)?.max(x.bits.len().max(y.bits.len()) as u32);
                        let (p, q) = (self.ext(&x, w), self.ext(&y, w));
                        let bits = if *op == BinOp::Add { self.add_bits(&p, &q, ZERO)? } else { self.sub_bits(&p, &q)? };
                        let mut s = Sym { bits, lo, hi };
                        s.bits.truncate(width_for(lo, hi).max(1) as usize);
                        s
                    }
                    BinOp::Mul => self.mul(&x, &y)?,
                    BinOp::Div | BinOp::Mod => {
                        let k = match (y.lo == y.hi, y.lo) {
                            (true, k) if k > 0 && k & (k - 1) == 0 => k.trailing_zeros(),
                            _ => return unsup("division/modulo by a non-power-of-two or variable"),
                        };
                        if x.lo < 0 {
                            return unsup("division/modulo of a possibly negative value");
                        }
                        if *op == BinOp::Div {
                            let mut bits: Vec<Ref> = x.bits.iter().skip(k as usize).copied().collect();
                            if bits.is_empty() {
                                bits.push(ZERO);
                            }
                            Sym { bits, lo: x.lo >> k, hi: x.hi >> k }
                        } else {
                            let mut bits: Vec<Ref> = x.bits.iter().take(k as usize).copied().collect();
                            bits.push(ZERO);
                            Sym { bits, lo: 0, hi: x.hi.min((1i128 << k) - 1) }
                        }
                    }
                    BinOp::Shl | BinOp::Shr => {
                        if y.lo != y.hi || !(0..64).contains(&y.lo) {
                            return unsup("shift by a variable amount");
                        }
                        let k = y.lo as usize;
                        if *op == BinOp::Shl {
                            let (lo, hi) = (x.lo << k, x.hi << k);
                            let w = Self::check_w(lo, hi)?;
                            let mut bits = vec![ZERO; k];
                            bits.extend(self.ext(&x, w.saturating_sub(k as u32).max(1)));
                            bits.truncate(w as usize);
                            Sym { bits, lo, hi }
                        } else {
                            let mut bits: Vec<Ref> = x.bits.iter().skip(k).copied().collect();
                            if bits.is_empty() {
                                bits.push(*x.bits.last().unwrap());
                            }
                            Sym { bits, lo: x.lo >> k, hi: x.hi >> k }
                        }
                    }
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                        let w = x.bits.len().max(y.bits.len()) as u32;
                        let (p, q) = (self.ext(&x, w), self.ext(&y, w));
                        let mut bits = vec![];
                        for i in 0..w as usize {
                            bits.push(match op {
                                BinOp::BitAnd => self.bdd.and(p[i], q[i])?,
                                BinOp::BitOr => self.bdd.or(p[i], q[i])?,
                                _ => self.bdd.xor(p[i], q[i])?,
                            });
                        }
                        let (lo, hi) = if x.lo >= 0 && y.lo >= 0 {
                            (0, (1i128 << (w - 1)) - 1)
                        } else {
                            (-(1i128 << (w - 1)), (1i128 << (w - 1)) - 1)
                        };
                        Sym { bits, lo, hi }
                    }
                    BinOp::And | BinOp::Or | BinOp::Implies => unreachable!(),
                }
            }
        })
    }

    /// Constraint: the variable's offset u stays below its domain size.
    pub fn domain(&mut self, vb: &VarBits) -> R<Ref> {
        let size = (vb.hi - vb.lo) as u128 + 1;
        if vb.nb == 0 || size == 1u128 << vb.nb {
            return Ok(ONE);
        }
        let mut bits: Vec<Ref> = (0..vb.nb).map(|j| self.bdd.var(vb.first + vb.nb - 1 - j)).collect::<Result<_, _>>()?;
        bits.push(ZERO);
        let u = Sym { bits, lo: 0, hi: (1i128 << vb.nb) - 1 };
        let k = Self::konst(vb.hi - vb.lo);
        let gt = self.lt(&k, &u)?;
        Ok(self.bdd.not(gt)?)
    }
}

/// Does this expression multiply / divide two non-constant terms?
pub fn is_nonlinear(e: &Expr) -> bool {
    match &*e.0 {
        Node::Const(_) | Node::Var(_) | Node::Bad(_) => false,
        Node::Un(_, a) => is_nonlinear(a),
        Node::Bin(op, a, b) => {
            (matches!(op, BinOp::Mul | BinOp::Div | BinOp::Mod) && !a.vars().is_empty() && !b.vars().is_empty())
                || is_nonlinear(a)
                || is_nonlinear(b)
        }
        Node::Ite(c, t, f) => is_nonlinear(c) || is_nonlinear(t) || is_nonlinear(f),
        Node::Inside(x, items) => {
            is_nonlinear(x)
                || items.iter().any(|it| match it {
                    SetItem::Val(v) => is_nonlinear(v),
                    SetItem::Range(a, b) => is_nonlinear(a) || is_nonlinear(b),
                })
        }
    }
}
