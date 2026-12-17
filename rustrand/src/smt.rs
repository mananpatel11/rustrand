//! SMT tier for partitions with nonlinear arithmetic (x*y, x/y): talks to a
//! persistent `z3 -in` process in SMT-LIB2 QF_BV.
//!
//! rustrand uses mathematical integers, so every partition is encoded with one
//! bit-vector width W chosen from a value-range analysis of all its
//! sub-expressions: wide enough that no operation can overflow, which makes
//! signed bit-vector arithmetic (bvadd, bvmul, bvsdiv, bvslt, ...) agree
//! exactly with i128 arithmetic. Bit-vectors are far easier for Z3 than
//! nonlinear integer arithmetic.
//!
//! An SMT solver returns *a* solution, not a random one. Randomness comes
//! from a random walk over the variables: for each variable, assert a random
//! half-space around a random pivot (falling back to the other half if that
//! is unsat), then fix the variable to the model's value. This spreads
//! solutions but is NOT uniform.

use crate::expr::{BinOp, Expr, Node, SetItem, UnOp, V};
use crate::problem::{CKind, Problem};
use crate::rng::Rng;
use crate::solver::Policy;
use std::cell::RefCell;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::OnceLock;

pub(crate) fn available() -> bool {
    static OK: OnceLock<bool> = OnceLock::new();
    *OK.get_or_init(|| {
        std::env::var("RUSTRAND_NO_SMT").is_err()
            && Command::new("z3").arg("-version").stdout(Stdio::null()).stderr(Stdio::null()).status().map_or(false, |s| s.success())
    })
}

struct Z3 {
    _child: Child,
    inp: ChildStdin,
    out: BufReader<ChildStdout>,
    /// partitions already loaded, guarded by activation literal `a<key>`;
    /// keeping them loaded lets Z3 reuse what it learned across calls
    loaded: std::collections::HashSet<u64>,
}

thread_local! { static Z3P: RefCell<Option<Z3>> = const { RefCell::new(None) }; }

impl Z3 {
    fn spawn() -> Option<Z3> {
        let mut child = Command::new("z3").args(["-in", "-t:5000"]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().ok()?;
        let inp = child.stdin.take()?;
        let out = BufReader::new(child.stdout.take()?);
        let mut z = Z3 { _child: child, inp, out, loaded: Default::default() };
        z.send("(set-option :print-success false)")?;
        z.send("(set-logic QF_BV)")?;
        Some(z)
    }
    fn send(&mut self, s: &str) -> Option<()> {
        writeln!(self.inp, "{s}").ok()?;
        self.inp.flush().ok()
    }
    fn line(&mut self) -> Option<String> {
        let mut l = String::new();
        if self.out.read_line(&mut l).ok()? == 0 {
            return None;
        }
        Some(l.trim().to_string())
    }
    /// "sat" / "unsat" / "unknown", under an activation literal
    fn check(&mut self, act: &str) -> Option<String> {
        self.send(&format!("(check-sat-assuming ({act}))"))?;
        let l = self.line()?;
        if l.starts_with("(error") {
            return None;
        }
        Some(l)
    }
    /// Value of a W-bit two's complement variable.
    fn value(&mut self, name: &str, w: u32) -> Option<i128> {
        self.send(&format!("(get-value ({name}))"))?;
        let mut s = String::new();
        loop {
            s.push_str(&self.line()?);
            s.push(' ');
            if s.matches('(').count() <= s.matches(')').count() {
                break;
            }
        }
        let lit = s.split_whitespace().find(|t| t.contains("#x") || t.contains("#b"))?;
        let lit = lit.trim_matches(|c| c == '(' || c == ')');
        let u = if let Some(h) = lit.strip_prefix("#x") {
            u128::from_str_radix(h, 16).ok()?
        } else {
            u128::from_str_radix(lit.strip_prefix("#b")?, 2).ok()?
        };
        Some(if w < 128 && (u >> (w - 1)) & 1 == 1 { (u as i128) - (1i128 << w) } else { u as i128 })
    }
}

/// Conservative value range of an expression (saturating); also records the
/// largest magnitude seen anywhere inside it.
fn range(e: &Expr, p: &Problem, maxabs: &mut i128) -> (i128, i128) {
    let r = match &*e.0 {
        Node::Const(v) => (*v, *v),
        Node::Var(v) => (p.vars[*v].lo, p.vars[*v].hi),
        Node::Bad(_) => (0, 0),
        Node::Un(op, a) => {
            let (lo, hi) = range(a, p, maxabs);
            match op {
                UnOp::Not => (0, 1),
                UnOp::Neg => (hi.saturating_neg(), lo.saturating_neg()),
                UnOp::BitNot => (hi.saturating_neg().saturating_sub(1), lo.saturating_neg().saturating_sub(1)),
            }
        }
        Node::Ite(c, t, f) => {
            range(c, p, maxabs);
            let (a, b) = (range(t, p, maxabs), range(f, p, maxabs));
            (a.0.min(b.0), a.1.max(b.1))
        }
        Node::Inside(x, items) => {
            range(x, p, maxabs);
            for it in items {
                match it {
                    SetItem::Val(v) => {
                        range(v, p, maxabs);
                    }
                    SetItem::Range(a, b) => {
                        range(a, p, maxabs);
                        range(b, p, maxabs);
                    }
                }
            }
            (0, 1)
        }
        Node::Bin(op, a, b) => {
            let (x, y) = (range(a, p, maxabs), range(b, p, maxabs));
            let m = |a: i128, b: i128| a.saturating_mul(b);
            match op {
                BinOp::Add => (x.0.saturating_add(y.0), x.1.saturating_add(y.1)),
                BinOp::Sub => (x.0.saturating_sub(y.1), x.1.saturating_sub(y.0)),
                BinOp::Mul => {
                    let c = [m(x.0, y.0), m(x.0, y.1), m(x.1, y.0), m(x.1, y.1)];
                    (*c.iter().min().unwrap(), *c.iter().max().unwrap())
                }
                BinOp::Div | BinOp::Mod | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                    let a = x.0.saturating_abs().max(x.1.saturating_abs()).max(y.0.saturating_abs()).max(y.1.saturating_abs());
                    let a = if matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) { a.saturating_mul(2) } else { a };
                    (a.saturating_neg(), a)
                }
                BinOp::Shl => {
                    let k = y.1.clamp(0, 125) as u32;
                    (x.0.saturating_mul(1i128 << k), x.1.saturating_mul(1i128 << k))
                }
                BinOp::Shr => (x.0.min(0), x.1.max(0)),
                _ => (0, 1),
            }
        }
    };
    *maxabs = (*maxabs).max(r.0.saturating_abs()).max(r.1.saturating_abs());
    r
}

enum T {
    I(String),
    B(String),
}

struct Enc {
    w: u32,
    /// per-partition variable name prefix
    pre: String,
}

impl Enc {
    fn k(&self, v: i128) -> String {
        let u = (v as u128) & ((1u128 << self.w) - 1);
        format!("(_ bv{u} {})", self.w)
    }
    fn int(&self, t: T) -> String {
        match t {
            T::I(s) => s,
            T::B(s) => format!("(ite {s} {} {})", self.k(1), self.k(0)),
        }
    }
    fn bool(&self, t: T) -> String {
        match t {
            T::B(s) => s,
            T::I(s) => format!("(distinct {s} {})", self.k(0)),
        }
    }
    fn tr(&self, e: &Expr) -> Option<T> {
        Some(match &*e.0 {
            Node::Const(v) => T::I(self.k(*v)),
            Node::Var(v) => T::I(format!("{}{v}", self.pre)),
            Node::Bad(_) => return None,
            Node::Un(op, a) => {
                let a = self.tr(a)?;
                match op {
                    UnOp::Not => T::B(format!("(not {})", self.bool(a))),
                    UnOp::Neg => T::I(format!("(bvneg {})", self.int(a))),
                    UnOp::BitNot => T::I(format!("(bvnot {})", self.int(a))),
                }
            }
            Node::Ite(c, t, f) => {
                let c = self.tr(c)?;
                let (t, f) = (self.tr(t)?, self.tr(f)?);
                T::I(format!("(ite {} {} {})", self.bool(c), self.int(t), self.int(f)))
            }
            Node::Inside(x, items) => {
                let x = self.tr(x)?;
                let x = self.int(x);
                let mut parts = vec![];
                for it in items {
                    parts.push(match it {
                        SetItem::Val(v) => {
                            let v = self.tr(v)?;
                            format!("(= {x} {})", self.int(v))
                        }
                        SetItem::Range(a, b) => {
                            let (a, b) = (self.tr(a)?, self.tr(b)?);
                            format!("(and (bvsle {} {x}) (bvsle {x} {}))", self.int(a), self.int(b))
                        }
                    });
                }
                T::B(if parts.is_empty() { "false".into() } else { format!("(or {})", parts.join(" ")) })
            }
            Node::Bin(op, a, b) => {
                if matches!(op, BinOp::Shl | BinOp::Shr) && b.as_const().is_none() {
                    return None; // variable shift amounts: let search handle it
                }
                let (x, y) = (self.tr(a)?, self.tr(b)?);
                match op {
                    BinOp::And | BinOp::Or | BinOp::Implies => {
                        let o = match op {
                            BinOp::And => "and",
                            BinOp::Or => "or",
                            _ => "=>",
                        };
                        T::B(format!("({o} {} {})", self.bool(x), self.bool(y)))
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let o = match op {
                            BinOp::Eq => "=",
                            BinOp::Ne => "distinct",
                            BinOp::Lt => "bvslt",
                            BinOp::Le => "bvsle",
                            BinOp::Gt => "bvsgt",
                            _ => "bvsge",
                        };
                        T::B(format!("({o} {} {})", self.int(x), self.int(y)))
                    }
                    _ => {
                        let o = match op {
                            BinOp::Add => "bvadd",
                            BinOp::Sub => "bvsub",
                            BinOp::Mul => "bvmul",
                            // truncating, like i128 (rustrand treats x/0 as an error)
                            BinOp::Div => "bvsdiv",
                            BinOp::Mod => "bvsrem",
                            BinOp::Shl => "bvshl",
                            BinOp::Shr => "bvashr",
                            BinOp::BitAnd => "bvand",
                            BinOp::BitOr => "bvor",
                            _ => "bvxor",
                        };
                        T::I(format!("({o} {} {})", self.int(x), self.int(y)))
                    }
                }
            }
        })
    }
}

/// Some(Some(values)) = sat, Some(None) = unsat, None = unknown/unsupported.
#[allow(clippy::too_many_arguments)]
pub(crate) fn solve(
    p: &Problem,
    comp: &[usize],
    exprs: &[Expr],
    policy: &[Policy],
    top: &[usize],
    randc_lists: &[Option<Vec<i128>>],
    rng: &mut Rng,
    key: u64,
) -> Option<Option<Vec<(usize, i128)>>> {
    let mut maxabs: i128 = 1;
    for &v in comp {
        maxabs = maxabs.max(p.vars[v].lo.saturating_abs()).max(p.vars[v].hi.saturating_abs());
    }
    for e in exprs {
        range(e, p, &mut maxabs);
    }
    let w = (128 - maxabs.leading_zeros() + 2).max(8);
    if w > 126 {
        return None;
    }
    let enc = Enc { w, pre: format!("k{key:x}_") };
    let asserts: Vec<String> = exprs.iter().map(|e| enc.tr(e).map(|t| enc.bool(t))).collect::<Option<_>>()?;
    Z3P.with(|cell| {
        let mut slot = cell.borrow_mut();
        if slot.is_none() {
            *slot = Z3::spawn();
        }
        let z = slot.as_mut()?;
        let r = run(z, &enc, p, comp, &asserts, policy, top, randc_lists, rng, key);
        if r.is_none() {
            *slot = None; // protocol trouble or timeout: start fresh next time
        }
        r
    })
}

#[allow(clippy::too_many_arguments)]
fn run(
    z: &mut Z3,
    enc: &Enc,
    p: &Problem,
    comp: &[usize],
    asserts: &[String],
    policy: &[Policy],
    top: &[usize],
    randc_lists: &[Option<Vec<i128>>],
    rng: &mut Rng,
    key: u64,
) -> Option<Option<Vec<(usize, i128)>>> {
    let act = format!("a{key:x}");
    let vn = |v: usize| format!("{}{v}", enc.pre);
    if !z.loaded.contains(&key) {
        z.send(&format!("(declare-const {act} Bool)"))?;
        for &v in comp {
            let vi = &p.vars[v];
            z.send(&format!("(declare-const {} (_ BitVec {}))", vn(v), enc.w))?;
            z.send(&format!("(assert (=> {act} (and (bvsle {} {n}) (bvsle {n} {}))))", enc.k(vi.lo), enc.k(vi.hi), n = vn(v)))?;
        }
        for a in asserts {
            z.send(&format!("(assert (=> {act} {a}))"))?;
        }
        z.loaded.insert(key);
    }
    z.send("(push 1)")?;
    for &v in comp {
        if let Some(x) = p.vars[v].state {
            z.send(&format!("(assert (= {} {}))", vn(v), enc.k(x)))?;
        }
    }
    let res = (|| -> Option<Option<Vec<(usize, i128)>>> {
        match z.check(&act)?.as_str() {
            "sat" => {}
            "unsat" => return Some(None),
            _ => return None,
        }
        let mut order: Vec<usize> = top.to_vec();
        order.extend(comp.iter().copied().filter(|v| !top.contains(v)));
        let mut out = vec![];
        let asg: Vec<Option<i128>> = p.vars.iter().map(|v| v.state).collect();
        for v in order.into_iter().filter(|&v| p.vars[v].state.is_none()) {
            let vi = &p.vars[v];
            let name = vn(v);
            let mut tries: Vec<String> = vec![];
            match policy[v] {
                Policy::Randc => {
                    for &c in randc_lists[v].as_deref().unwrap_or(&[]) {
                        tries.push(format!("(= {name} {})", enc.k(c)));
                    }
                }
                Policy::Dist(ci) => {
                    if let CKind::Dist { items, .. } = &p.cons[ci].kind {
                        let mut its: Vec<(f64, String)> = vec![];
                        for it in items {
                            if let (V::K(a), V::K(c), V::K(w)) = (it.lo.eval3(&asg), it.hi.eval3(&asg), it.weight.eval3(&asg)) {
                                let tot = if it.per_range { w as f64 } else { w as f64 * (c - a + 1) as f64 };
                                // weighted random permutation (Efraimidis–Spirakis keys)
                                let key = rng.f64().powf(1.0 / tot.max(1e-9));
                                its.push((key, format!("(and (bvsle {} {name}) (bvsle {name} {}))", enc.k(a), enc.k(c))));
                            }
                        }
                        its.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
                        tries.extend(its.into_iter().map(|x| x.1));
                    }
                }
                _ => {}
            }
            let pivot = rng.range(vi.lo, vi.hi);
            let (ge, le) = (format!("(bvsge {name} {})", enc.k(pivot)), format!("(bvsle {name} {})", enc.k(pivot)));
            if rng.next_u64() & 1 == 0 {
                tries.extend([ge, le]);
            } else {
                tries.extend([le, ge]);
            }
            let mut fixed = false;
            for t in tries {
                z.send("(push 1)")?;
                z.send(&format!("(assert {t})"))?;
                match z.check(&act)?.as_str() {
                    "sat" => {
                        let val = z.value(&name, enc.w)?;
                        z.send("(pop 1)")?;
                        z.send(&format!("(assert (= {name} {}))", enc.k(val)))?;
                        out.push((v, val));
                        fixed = true;
                        break;
                    }
                    "unsat" => z.send("(pop 1)")?,
                    _ => {
                        z.send("(pop 1)")?;
                        return None;
                    }
                }
            }
            if !fixed {
                return Some(None);
            }
        }
        Some(Some(out))
    })();
    z.send("(pop 1)")?;
    res
}
