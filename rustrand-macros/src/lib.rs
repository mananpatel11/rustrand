//! Proc macros that give `rustrand` SystemVerilog-flavoured constraint syntax.
//!
//! Written without `syn`/`quote` (zero dependencies): a tiny lexer turns the
//! token stream into operator tokens, a Pratt parser builds a constraint AST,
//! and code generation emits plain Rust that builds `rustrand::Expr` trees.
//!
//! Supported constraint items (inside `constraint name { ... }` or an inline
//! `randomize_with!` block):
//!
//! ```text
//! expr;                                  // hard constraint
//! soft expr;                             // soft constraint (later = higher priority)
//! expr -> item | { items }               // implication
//! if (expr) item|{..} [else item|{..}]   // conditional
//! x inside { 1, 2, [4:7], LIMIT };       // set membership (any expression position)
//! x dist { 0 := 10, [1:3] :/ 30, 7 := 5 };
//! solve a, b before c;
//! foreach (arr[i]) item|{..}             // fixed-size array fields, i is a constant
//! unique { a, b, arr };
//! ```
//! Operators: `! ~ -` (unary), `* / %`, `+ -`, `<< >>`, `< <= > >=`, `inside`,
//! `== !=`, `&`, `^`, `|`, `&&`, `||`, `?:`, `->`. Also `arr[i]`, `arr.sum()`,
//! `arr.size()`. Identifiers that are not fields or loop variables are taken
//! from the surrounding Rust scope (constants, locals) as non-random values.

use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};
use std::collections::HashSet;
use std::fmt::Write;

// ───────────────────────────── lexing ──────────────────────────────

#[derive(Clone, Debug)]
enum Tok {
    Id(String, Span),
    P(String, Span),
    Lit(String, Span),
    G(Delimiter, Vec<Tok>, Span, TokenStream),
}

impl Tok {
    fn span(&self) -> Span {
        match self {
            Tok::Id(_, s) | Tok::P(_, s) | Tok::Lit(_, s) | Tok::G(_, _, s, _) => *s,
        }
    }
    fn is_p(&self, p: &str) -> bool {
        matches!(self, Tok::P(x, _) if x == p)
    }
    fn is_id(&self, p: &str) -> bool {
        matches!(self, Tok::Id(x, _) if x == p)
    }
    fn text(&self) -> String {
        match self {
            Tok::Id(s, _) | Tok::P(s, _) | Tok::Lit(s, _) => s.clone(),
            Tok::G(d, _, _, ts) => {
                let (o, c) = match d {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::None => ("", ""),
                };
                format!("{o}{ts}{c}")
            }
        }
    }
}

const MULTI: &[&str] = &[
    "..=", "->", "==", "!=", "<=", ">=", "&&", "||", ":=", ":/", "<<", ">>", "..", "::",
];

fn lex(ts: TokenStream) -> Vec<Tok> {
    let mut out = vec![];
    let mut run: Vec<(char, Span)> = vec![];
    let flush = |run: &mut Vec<(char, Span)>, out: &mut Vec<Tok>| {
        let mut i = 0;
        while i < run.len() {
            let mut matched = false;
            for m in MULTI {
                let n = m.len();
                if i + n <= run.len() {
                    let s: String = run[i..i + n].iter().map(|c| c.0).collect();
                    if s == *m {
                        out.push(Tok::P(s, run[i].1));
                        i += n;
                        matched = true;
                        break;
                    }
                }
            }
            if !matched {
                out.push(Tok::P(run[i].0.to_string(), run[i].1));
                i += 1;
            }
        }
        run.clear();
    };
    for tt in ts {
        match tt {
            TokenTree::Punct(p) => {
                run.push((p.as_char(), p.span()));
                if p.spacing() == Spacing::Alone {
                    flush(&mut run, &mut out);
                }
            }
            other => {
                flush(&mut run, &mut out);
                match other {
                    TokenTree::Ident(i) => out.push(Tok::Id(i.to_string(), i.span())),
                    TokenTree::Literal(l) => out.push(Tok::Lit(l.to_string(), l.span())),
                    TokenTree::Group(g) => {
                        out.push(Tok::G(g.delimiter(), lex(g.stream()), g.span(), g.stream()))
                    }
                    TokenTree::Punct(_) => unreachable!(),
                }
            }
        }
    }
    flush(&mut run, &mut out);
    out
}

// ───────────────────────────── errors ──────────────────────────────

struct Error(Span, String);
type R<T> = Result<T, Error>;

fn compile_error(e: Error, item_level: bool) -> TokenStream {
    let Error(span, msg) = e;
    let mut ts = TokenStream::new();
    let mut bang = Punct::new('!', Spacing::Alone);
    bang.set_span(span);
    let mut lit = Literal::string(&msg);
    lit.set_span(span);
    let mut g = Group::new(Delimiter::Parenthesis, TokenStream::from(TokenTree::Literal(lit)));
    g.set_span(span);
    ts.extend([
        TokenTree::Punct({
            let mut p = Punct::new(':', Spacing::Joint);
            p.set_span(span);
            p
        }),
        TokenTree::Punct({
            let mut p = Punct::new(':', Spacing::Alone);
            p.set_span(span);
            p
        }),
        TokenTree::Ident(Ident::new("core", span)),
        TokenTree::Punct({
            let mut p = Punct::new(':', Spacing::Joint);
            p.set_span(span);
            p
        }),
        TokenTree::Punct({
            let mut p = Punct::new(':', Spacing::Alone);
            p.set_span(span);
            p
        }),
        TokenTree::Ident(Ident::new("compile_error", span)),
        TokenTree::Punct(bang),
        TokenTree::Group(g),
    ]);
    if item_level {
        let mut semi = Punct::new(';', Spacing::Alone);
        semi.set_span(span);
        ts.extend([TokenTree::Punct(semi)]);
    }
    ts
}

// ───────────────────────────── parser ──────────────────────────────

struct Parser {
    t: Vec<Tok>,
    i: usize,
    end_span: Span,
}

impl Parser {
    fn new(t: Vec<Tok>, end_span: Span) -> Self {
        Parser { t, i: 0, end_span }
    }
    fn peek(&self) -> Option<&Tok> {
        self.t.get(self.i)
    }
    fn peek_at(&self, k: usize) -> Option<&Tok> {
        self.t.get(self.i + k)
    }
    fn next(&mut self) -> Option<Tok> {
        let t = self.t.get(self.i).cloned();
        self.i += 1;
        t
    }
    fn at_end(&self) -> bool {
        self.i >= self.t.len()
    }
    fn span(&self) -> Span {
        self.peek().map(|t| t.span()).unwrap_or(self.end_span)
    }
    fn err<T>(&self, msg: impl Into<String>) -> R<T> {
        Err(Error(self.span(), msg.into()))
    }
    fn eat_p(&mut self, p: &str) -> bool {
        if self.peek().map_or(false, |t| t.is_p(p)) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn expect_p(&mut self, p: &str) -> R<()> {
        if self.eat_p(p) {
            Ok(())
        } else {
            self.err(format!("expected `{p}`"))
        }
    }
    fn eat_id(&mut self, p: &str) -> bool {
        if self.peek().map_or(false, |t| t.is_id(p)) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn ident(&mut self) -> R<(String, Span)> {
        match self.next() {
            Some(Tok::Id(s, sp)) => Ok((s, sp)),
            Some(t) => Err(Error(t.span(), "expected identifier".into())),
            None => Err(Error(self.end_span, "expected identifier".into())),
        }
    }
    fn group(&mut self, d: Delimiter, what: &str) -> R<(Vec<Tok>, Span, TokenStream)> {
        match self.next() {
            Some(Tok::G(dd, v, sp, ts)) if dd == d => Ok((v, sp, ts)),
            Some(t) => Err(Error(t.span(), format!("expected {what}"))),
            None => Err(Error(self.end_span, format!("expected {what}"))),
        }
    }
}

/// Split a token list on top-level occurrences of punct `sep`.
fn split(toks: &[Tok], sep: &str) -> Vec<Vec<Tok>> {
    let mut out = vec![vec![]];
    for t in toks {
        if t.is_p(sep) {
            out.push(vec![]);
        } else {
            out.last_mut().unwrap().push(t.clone());
        }
    }
    if out.last().map_or(false, |v| v.is_empty()) && out.len() > 1 {
        out.pop();
    }
    out
}

#[derive(Clone, Debug)]
enum E {
    Lit(String),
    Bool(bool),
    Id(String, Span),
    Index(String, Box<E>, Span),
    Method(String, String, Span),
    Un(&'static str, Box<E>),
    Bin(&'static str, Box<E>, Box<E>),
    Tern(Box<E>, Box<E>, Box<E>),
    Inside(Box<E>, Vec<SetIt>),
}

#[derive(Clone, Debug)]
enum SetIt {
    V(E),
    R(E, E),
}

#[derive(Clone, Debug)]
struct DistIt {
    lo: E,
    hi: E,
    w: E,
    per_range: bool,
}

#[derive(Clone, Debug)]
enum Item {
    Hard(E),
    Soft(E),
    Before(Vec<E>, Vec<E>),
    If(E, Vec<Item>, Vec<Item>),
    Impl(E, Vec<Item>),
    Foreach(String, Span, String, Vec<Item>),
    Unique(Vec<E>),
    Dist(E, Vec<DistIt>),
}

fn infix(t: &Tok) -> Option<(u8, u8, &'static str)> {
    let p = match t {
        Tok::P(p, _) => p.as_str(),
        Tok::Id(s, _) if s == "inside" => return Some((19, 20, "inside")),
        _ => return None,
    };
    Some(match p {
        "->" => (3, 2, "implies"),
        "?" => (5, 4, "?"),
        "||" => (7, 8, "or"),
        "&&" => (9, 10, "and"),
        "|" => (11, 12, "bitor"),
        "^" => (13, 14, "bitxor"),
        "&" => (15, 16, "bitand"),
        "==" => (17, 18, "eq"),
        "!=" => (17, 18, "ne"),
        "<" => (19, 20, "lt"),
        "<=" => (19, 20, "le"),
        ">" => (19, 20, "gt"),
        ">=" => (19, 20, "ge"),
        "<<" => (21, 22, "shl"),
        ">>" => (21, 22, "shr"),
        "+" => (23, 24, "add"),
        "-" => (23, 24, "sub"),
        "*" => (25, 26, "mul"),
        "/" => (25, 26, "div"),
        "%" => (25, 26, "rem"),
        _ => return None,
    })
}

/// Item-level expressions stop before `->` so the item parser can accept a
/// `{ ... }` block on the right-hand side.
const NO_IMPLIES: u8 = 4;

impl Parser {
    fn expr_all(toks: Vec<Tok>, span: Span) -> R<E> {
        let mut p = Parser::new(toks, span);
        if p.at_end() {
            return p.err("expected expression");
        }
        let e = p.expr(0)?;
        if !p.at_end() {
            return p.err("unexpected token in expression");
        }
        Ok(e)
    }

    fn expr(&mut self, min_bp: u8) -> R<E> {
        let mut lhs = self.prefix()?;
        loop {
            let Some(t) = self.peek() else { break };
            let Some((l, r, op)) = infix(t) else { break };
            if l < min_bp {
                break;
            }
            self.next();
            lhs = match op {
                "inside" => {
                    let (inner, sp, _) = self.group(Delimiter::Brace, "`{ ... }` after inside")?;
                    E::Inside(Box::new(lhs), parse_set(inner, sp)?)
                }
                "?" => {
                    let t = self.expr(0)?;
                    self.expect_p(":")?;
                    let f = self.expr(r)?;
                    E::Tern(Box::new(lhs), Box::new(t), Box::new(f))
                }
                _ => {
                    let rhs = self.expr(r)?;
                    E::Bin(op, Box::new(lhs), Box::new(rhs))
                }
            };
        }
        Ok(lhs)
    }

    fn prefix(&mut self) -> R<E> {
        let sp = self.span();
        match self.next() {
            Some(Tok::Lit(s, _)) => Ok(E::Lit(s)),
            Some(Tok::P(p, _)) if p == "!" => Ok(E::Un("not", Box::new(self.expr(27)?))),
            Some(Tok::P(p, _)) if p == "-" => Ok(E::Un("neg", Box::new(self.expr(27)?))),
            Some(Tok::P(p, _)) if p == "~" => Ok(E::Un("bitnot", Box::new(self.expr(27)?))),
            Some(Tok::P(p, _)) if p == "+" => self.expr(27),
            Some(Tok::G(Delimiter::Parenthesis, inner, gsp, _)) => Parser::expr_all(inner, gsp),
            Some(Tok::Id(s, isp)) => {
                if s == "true" {
                    return Ok(E::Bool(true));
                }
                if s == "false" {
                    return Ok(E::Bool(false));
                }
                if let Some(Tok::G(Delimiter::Bracket, inner, gsp, _)) = self.peek().cloned() {
                    self.next();
                    let idx = Parser::expr_all(inner, gsp)?;
                    return Ok(E::Index(s, Box::new(idx), isp));
                }
                if self.peek().map_or(false, |t| t.is_p("."))
                    && matches!(self.peek_at(1), Some(Tok::Id(..)))
                {
                    self.next();
                    let (m, msp) = self.ident()?;
                    let (args, _, _) = self.group(Delimiter::Parenthesis, "`()`")?;
                    if !args.is_empty() {
                        return Err(Error(msp, "methods take no arguments".into()));
                    }
                    if m != "sum" && m != "size" && m != "len" {
                        return Err(Error(msp, format!("unsupported method `{m}` (sum, size)")));
                    }
                    return Ok(E::Method(s, m, isp));
                }
                Ok(E::Id(s, isp))
            }
            Some(t) => Err(Error(t.span(), "expected expression".into())),
            None => Err(Error(sp, "expected expression".into())),
        }
    }

    fn items(&mut self) -> R<Vec<Item>> {
        let mut v = vec![];
        while !self.at_end() {
            v.push(self.item()?);
        }
        Ok(v)
    }

    fn body(&mut self) -> R<Vec<Item>> {
        if let Some(Tok::G(Delimiter::Brace, inner, sp, _)) = self.peek().cloned() {
            self.next();
            self.eat_p(";");
            return Parser::new(inner, sp).items();
        }
        Ok(vec![self.item()?])
    }

    fn item(&mut self) -> R<Item> {
        if self.eat_id("soft") {
            let e = self.expr(0)?;
            self.expect_p(";")?;
            return Ok(Item::Soft(e));
        }
        if self.eat_id("solve") {
            let mut lhs_t = vec![];
            while !self.peek().map_or(true, |t| t.is_id("before")) {
                lhs_t.push(self.next().unwrap());
            }
            if !self.eat_id("before") {
                return self.err("expected `before`");
            }
            let mut rhs_t = vec![];
            while !self.peek().map_or(true, |t| t.is_p(";")) {
                rhs_t.push(self.next().unwrap());
            }
            self.expect_p(";")?;
            let sp = self.span();
            let lhs = split(&lhs_t, ",").into_iter().map(|t| Parser::expr_all(t, sp)).collect::<R<Vec<_>>>()?;
            let rhs = split(&rhs_t, ",").into_iter().map(|t| Parser::expr_all(t, sp)).collect::<R<Vec<_>>>()?;
            return Ok(Item::Before(lhs, rhs));
        }
        if self.eat_id("if") {
            let (c, csp, _) = self.group(Delimiter::Parenthesis, "`(condition)`")?;
            let cond = Parser::expr_all(c, csp)?;
            let then = self.body()?;
            let els = if self.eat_id("else") { self.body()? } else { vec![] };
            return Ok(Item::If(cond, then, els));
        }
        if self.eat_id("foreach") {
            let (inner, gsp, _) = self.group(Delimiter::Parenthesis, "`(arr[i])`")?;
            let mut p = Parser::new(inner, gsp);
            let (arr, asp) = p.ident()?;
            let (idx, isp, _) = p.group(Delimiter::Bracket, "`[i]`")?;
            let mut ip = Parser::new(idx, isp);
            let (i, _) = ip.ident()?;
            let body = self.body()?;
            return Ok(Item::Foreach(arr, asp, i, body));
        }
        if self.eat_id("unique") {
            let (inner, sp, _) = self.group(Delimiter::Brace, "`{ ... }`")?;
            self.expect_p(";")?;
            let es = split(&inner, ",").into_iter().map(|t| Parser::expr_all(t, sp)).collect::<R<Vec<_>>>()?;
            return Ok(Item::Unique(es));
        }
        let e = self.expr(NO_IMPLIES)?;
        if self.eat_id("dist") {
            let (inner, sp, _) = self.group(Delimiter::Brace, "`{ ... }` after dist")?;
            self.expect_p(";")?;
            return Ok(Item::Dist(e, parse_dist(inner, sp)?));
        }
        if self.eat_p("->") {
            let b = self.body()?;
            return Ok(Item::Impl(e, b));
        }
        if self.at_end() {
            return self.err("expected `;` after constraint");
        }
        self.expect_p(";")?;
        Ok(Item::Hard(e))
    }
}

fn parse_range_or_val(toks: Vec<Tok>, sp: Span) -> R<SetIt> {
    if toks.len() == 1 {
        if let Tok::G(Delimiter::Bracket, inner, gsp, _) = &toks[0] {
            let parts = split(inner, ":");
            if parts.len() != 2 {
                return Err(Error(*gsp, "expected `[lo:hi]`".into()));
            }
            return Ok(SetIt::R(
                Parser::expr_all(parts[0].clone(), *gsp)?,
                Parser::expr_all(parts[1].clone(), *gsp)?,
            ));
        }
    }
    Ok(SetIt::V(Parser::expr_all(toks, sp)?))
}

fn parse_set(toks: Vec<Tok>, sp: Span) -> R<Vec<SetIt>> {
    split(&toks, ",").into_iter().map(|t| parse_range_or_val(t, sp)).collect()
}

fn parse_dist(toks: Vec<Tok>, sp: Span) -> R<Vec<DistIt>> {
    let mut out = vec![];
    for piece in split(&toks, ",") {
        let pos = piece.iter().position(|t| t.is_p(":=") || t.is_p(":/"));
        let Some(pos) = pos else {
            let s = piece.first().map(|t| t.span()).unwrap_or(sp);
            return Err(Error(s, "dist item needs `:=` or `:/` weight".into()));
        };
        let per_range = piece[pos].is_p(":/");
        let w = Parser::expr_all(piece[pos + 1..].to_vec(), sp)?;
        let (lo, hi) = match parse_range_or_val(piece[..pos].to_vec(), sp)? {
            SetIt::V(e) => (e.clone(), e),
            SetIt::R(a, b) => (a, b),
        };
        out.push(DistIt { lo, hi, w, per_range });
    }
    Ok(out)
}

// ───────────────────────────── codegen ─────────────────────────────

struct Cg {
    /// identifiers bound to rand/non-rand fields (Expr or Vec<Expr>)
    known: HashSet<String>,
    loopvars: Vec<String>,
    n: usize,
}

impl Cg {
    fn fresh(&mut self, base: &str) -> String {
        self.n += 1;
        format!("__{base}{}", self.n)
    }

    fn expr(&self, e: &E) -> R<String> {
        Ok(match e {
            E::Lit(s) => format!("::rustrand::Expr::konst(({s}) as i128)"),
            E::Bool(b) => format!("::rustrand::Expr::konst({})", *b as i32),
            E::Id(s, _) => {
                if self.loopvars.contains(s) {
                    format!("::rustrand::Expr::konst(({s}) as i128)")
                } else if self.known.contains(s) {
                    format!("::rustrand::AsExpr::as_expr(&{s})")
                } else {
                    format!("::rustrand::Expr::konst(({s}) as i128)")
                }
            }
            E::Index(a, idx, sp) => {
                if !self.known.contains(a) {
                    return Err(Error(*sp, format!("`{a}` is not an array field in scope")));
                }
                format!("::rustrand::index(&{a}, {})", self.rust_int(idx)?)
            }
            E::Method(a, m, sp) => {
                if !self.known.contains(a) {
                    return Err(Error(*sp, format!("`{a}` is not an array field in scope")));
                }
                match m.as_str() {
                    "sum" => format!("::rustrand::sum(&::rustrand::ExprList::exprs(&{a}))"),
                    _ => format!("::rustrand::Expr::konst(::rustrand::ExprList::exprs(&{a}).len() as i128)"),
                }
            }
            E::Un(op, a) => format!("::rustrand::ops::{op}({})", self.expr(a)?),
            E::Bin(op, a, b) => format!("::rustrand::ops::{op}({}, {})", self.expr(a)?, self.expr(b)?),
            E::Tern(c, a, b) => {
                format!("::rustrand::ops::ite({}, {}, {})", self.expr(c)?, self.expr(a)?, self.expr(b)?)
            }
            E::Inside(x, items) => {
                let mut s = format!("::rustrand::ops::inside({}, vec![", self.expr(x)?);
                for it in items {
                    match it {
                        SetIt::V(v) => write!(s, "::rustrand::SetItem::val({}),", self.expr(v)?).unwrap(),
                        SetIt::R(a, b) => {
                            write!(s, "::rustrand::SetItem::range({}, {}),", self.expr(a)?, self.expr(b)?).unwrap()
                        }
                    }
                }
                s.push_str("])");
                s
            }
        })
    }

    /// Array indices must be compile-time-ish integers: literals, loop
    /// variables, Rust constants, and arithmetic over them.
    fn rust_int(&self, e: &E) -> R<String> {
        Ok(match e {
            E::Lit(s) => format!("(({s}) as i128)"),
            E::Id(s, sp) => {
                if self.loopvars.contains(s) {
                    format!("(({s}) as i128)")
                } else if self.known.contains(s) {
                    return Err(Error(
                        *sp,
                        format!("random variable `{s}` used as an array index (only constant indices are supported)"),
                    ));
                } else {
                    format!("(({s}) as i128)")
                }
            }
            E::Bin(op, a, b) => {
                let o = match *op {
                    "add" => "+",
                    "sub" => "-",
                    "mul" => "*",
                    "div" => "/",
                    "rem" => "%",
                    _ => return Err(Error(Span::call_site(), "unsupported operator in array index".into())),
                };
                format!("({} {o} {})", self.rust_int(a)?, self.rust_int(b)?)
            }
            E::Un("neg", a) => format!("(-{})", self.rust_int(a)?),
            _ => return Err(Error(Span::call_site(), "unsupported array index expression".into())),
        })
    }

    fn list(&self, e: &E) -> R<String> {
        match e {
            E::Id(s, _) if self.known.contains(s) && !self.loopvars.contains(s) => {
                Ok(format!("::rustrand::ExprList::exprs(&{s})"))
            }
            _ => Ok(format!("vec![{}]", self.expr(e)?)),
        }
    }

    fn items(&mut self, items: &[Item], g: &str, out: &mut String) -> R<()> {
        for it in items {
            self.item(it, g, out)?;
        }
        Ok(())
    }

    fn item(&mut self, it: &Item, g: &str, out: &mut String) -> R<()> {
        match it {
            Item::Hard(e) => writeln!(out, "__p.hard(__blk, &{g}, {});", self.expr(e)?).unwrap(),
            Item::Soft(e) => writeln!(out, "__p.soft(__blk, &{g}, {});", self.expr(e)?).unwrap(),
            Item::Dist(e, items) => {
                let mut s = String::from("vec![");
                for d in items {
                    write!(
                        s,
                        "::rustrand::DistItem::new({}, {}, {}, {}),",
                        self.expr(&d.lo)?,
                        self.expr(&d.hi)?,
                        self.expr(&d.w)?,
                        d.per_range
                    )
                    .unwrap();
                }
                s.push(']');
                writeln!(out, "__p.dist(__blk, &{g}, {}, {s});", self.expr(e)?).unwrap();
            }
            Item::Before(a, b) => {
                if g != "__g0" {
                    return Err(Error(Span::call_site(), "solve...before cannot be conditional".into()));
                }
                let la = a.iter().map(|e| self.list(e)).collect::<R<Vec<_>>>()?.join(", ");
                let lb = b.iter().map(|e| self.list(e)).collect::<R<Vec<_>>>()?.join(", ");
                writeln!(out, "__p.solve_before(&[{la}].concat(), &[{lb}].concat());").unwrap();
            }
            Item::Unique(es) => {
                let l = es.iter().map(|e| self.list(e)).collect::<R<Vec<_>>>()?.join(", ");
                writeln!(out, "__p.hard(__blk, &{g}, ::rustrand::unique([{l}].concat()));").unwrap();
            }
            Item::Impl(c, body) => {
                let ng = self.fresh("g");
                writeln!(out, "{{ let {ng} = ::rustrand::guard_and(&{g}, {});", self.expr(c)?).unwrap();
                self.items(body, &ng, out)?;
                out.push_str("}\n");
            }
            Item::If(c, t, f) => {
                let cv = self.fresh("c");
                let gt = self.fresh("g");
                let gf = self.fresh("g");
                writeln!(out, "{{ let {cv} = {};", self.expr(c)?).unwrap();
                writeln!(out, "let {gt} = ::rustrand::guard_and(&{g}, {cv}.clone());").unwrap();
                self.items(t, &gt, out)?;
                if !f.is_empty() {
                    writeln!(out, "let {gf} = ::rustrand::guard_and(&{g}, ::rustrand::ops::not({cv}.clone()));").unwrap();
                    self.items(f, &gf, out)?;
                }
                out.push_str("}\n");
            }
            Item::Foreach(arr, sp, i, body) => {
                if !self.known.contains(arr) {
                    return Err(Error(*sp, format!("`{arr}` is not an array field in scope")));
                }
                writeln!(out, "for {i} in 0..::rustrand::ExprList::exprs(&{arr}).len() {{").unwrap();
                self.loopvars.push(i.clone());
                self.items(body, g, out)?;
                self.loopvars.pop();
                out.push_str("}\n");
            }
        }
        Ok(())
    }
}

// ───────────────────────────── randclass! ──────────────────────────

#[derive(Clone)]
enum FTy {
    Scalar(String),
    Array(String, String),
    Other,
}

struct Field {
    vis: String,
    name: String,
    ty_text: String,
    ty: FTy,
    rand: Option<&'static str>, // "rand" | "randc"
    attrs: String,
}

const INT_TYPES: &[&str] = &["bool", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "usize", "isize"];

fn classify(ty: &[Tok]) -> FTy {
    if ty.len() == 1 {
        match &ty[0] {
            Tok::Id(s, _) if INT_TYPES.contains(&s.as_str()) => return FTy::Scalar(s.clone()),
            Tok::G(Delimiter::Bracket, inner, _, _) => {
                let parts = split(inner, ";");
                if parts.len() == 2 && parts[0].len() == 1 {
                    if let Tok::Id(s, _) = &parts[0][0] {
                        if INT_TYPES.contains(&s.as_str()) {
                            let len: Vec<String> = parts[1].iter().map(|t| t.text()).collect();
                            return FTy::Array(s.clone(), len.join(" "));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    FTy::Other
}

fn tokens_text(t: &[Tok]) -> String {
    t.iter().map(|x| x.text()).collect::<Vec<_>>().join(" ")
}

fn parse_vis(p: &mut Parser) -> String {
    if p.eat_id("pub") {
        if let Some(Tok::G(Delimiter::Parenthesis, _, _, ts)) = p.peek().cloned() {
            p.next();
            return format!("pub({ts})");
        }
        return "pub".into();
    }
    String::new()
}

fn parse_attrs(p: &mut Parser) -> String {
    let mut s = String::new();
    while p.peek().map_or(false, |t| t.is_p("#")) {
        if let Some(Tok::G(Delimiter::Bracket, _, _, ts)) = p.peek_at(1).cloned() {
            p.next();
            p.next();
            write!(s, "#[{ts}] ").unwrap();
        } else {
            break;
        }
    }
    s
}

fn lo_hi(ty: &str) -> (String, String) {
    if ty == "bool" {
        ("0i128".into(), "1i128".into())
    } else {
        (format!("({ty}::MIN as i128)"), format!("({ty}::MAX as i128)"))
    }
}

fn writeback(ty: &str, val: &str) -> String {
    if ty == "bool" {
        format!("({val} != 0)")
    } else {
        format!("({val} as {ty})")
    }
}

fn randclass_impl(input: TokenStream) -> R<String> {
    let toks = lex(input);
    let mut p = Parser::new(toks, Span::call_site());
    let attrs = parse_attrs(&mut p);
    let vis = parse_vis(&mut p);
    if !p.eat_id("struct") {
        return p.err("expected `struct`");
    }
    let (name, _) = p.ident()?;
    let (body, bsp, _) = p.group(Delimiter::Brace, "struct body `{ ... }`")?;

    // fields — split on top-level commas, ignoring commas inside <...>
    let mut pieces: Vec<Vec<Tok>> = vec![vec![]];
    let mut angle = 0i32;
    for t in body {
        if t.is_p("<") {
            angle += 1;
        }
        if t.is_p(">") {
            angle -= 1;
        }
        if t.is_p(">>") {
            angle -= 2;
        }
        if t.is_p(",") && angle == 0 {
            pieces.push(vec![]);
        } else {
            pieces.last_mut().unwrap().push(t);
        }
    }
    let mut fields = vec![];
    for piece in pieces.into_iter().filter(|v| !v.is_empty()) {
        let mut fp = Parser::new(piece, bsp);
        let fattrs = parse_attrs(&mut fp);
        let fvis = parse_vis(&mut fp);
        let rand = if fp.eat_id("rand") {
            Some("rand")
        } else if fp.eat_id("randc") {
            Some("randc")
        } else {
            None
        };
        let (fname, fsp) = fp.ident()?;
        fp.expect_p(":")?;
        let ty_toks: Vec<Tok> = fp.t[fp.i..].to_vec();
        if ty_toks.is_empty() {
            return Err(Error(fsp, "expected field type".into()));
        }
        let ty = classify(&ty_toks);
        if rand.is_some() && matches!(ty, FTy::Other) {
            return Err(Error(
                fsp,
                format!("rand field `{fname}` must be bool, an integer type up to 64 bits, or a fixed array of those"),
            ));
        }
        fields.push(Field {
            vis: fvis,
            name: fname,
            ty_text: tokens_text(&ty_toks),
            ty,
            rand,
            attrs: fattrs,
        });
    }

    // constraint blocks and hooks
    let mut blocks: Vec<(String, Vec<Item>)> = vec![];
    let mut pre = String::new();
    let mut post = String::new();
    while !p.at_end() {
        if p.eat_id("constraint") {
            let (bname, _) = p.ident()?;
            let (inner, sp, _) = p.group(Delimiter::Brace, "constraint block `{ ... }`")?;
            let items = Parser::new(inner, sp).items()?;
            blocks.push((bname, items));
        } else if p.eat_id("pre_randomize") {
            let (_, _, ts) = p.group(Delimiter::Brace, "`{ ... }`")?;
            pre = ts.to_string();
        } else if p.eat_id("post_randomize") {
            let (_, _, ts) = p.group(Delimiter::Brace, "`{ ... }`")?;
            post = ts.to_string();
        } else {
            return p.err("expected `constraint`, `pre_randomize` or `post_randomize`");
        }
    }

    let vars_ty = format!("__RustrandVars_{name}");
    let mut o = String::new();

    // struct
    writeln!(o, "{attrs} #[derive(Clone)] {vis} struct {name} {{").unwrap();
    for f in &fields {
        writeln!(o, "{} {} {}: {},", f.attrs, f.vis, f.name, f.ty_text).unwrap();
    }
    writeln!(o, "#[doc(hidden)] pub __rustrand: ::rustrand::ClassState, }}").unwrap();

    // vars struct
    writeln!(o, "#[doc(hidden)] #[allow(non_camel_case_types, dead_code)] {vis} struct {vars_ty} {{").unwrap();
    for f in &fields {
        match f.ty {
            FTy::Scalar(_) => writeln!(o, "pub {}: ::rustrand::Expr,", f.name).unwrap(),
            FTy::Array(..) => writeln!(o, "pub {}: ::std::vec::Vec<::rustrand::Expr>,", f.name).unwrap(),
            FTy::Other => {}
        }
    }
    o.push_str("}\n");

    // Default + Debug
    writeln!(o, "impl ::core::default::Default for {name} {{ fn default() -> Self {{ Self {{").unwrap();
    for f in &fields {
        match &f.ty {
            // arrays longer than 32 have no Default impl in std
            FTy::Array(_, len) => writeln!(o, "{}: [::core::default::Default::default(); {len}],", f.name).unwrap(),
            _ => writeln!(o, "{}: ::core::default::Default::default(),", f.name).unwrap(),
        }
    }
    o.push_str("__rustrand: ::core::default::Default::default(), } } }\n");
    writeln!(o, "impl ::core::fmt::Debug for {name} {{ fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ __f.debug_struct({:?})", name).unwrap();
    for f in &fields {
        writeln!(o, ".field({:?}, &self.{})", f.name, f.name).unwrap();
    }
    o.push_str(".finish() } }\n");

    // impl
    writeln!(o, "#[allow(unused_variables, unused_mut, unused_braces, clippy::all)] impl {name} {{").unwrap();
    o.push_str("pub fn randomize(&mut self) -> ::core::result::Result<(), ::rustrand::RandError> { self.randomize_with(|_, _| {}) }\n");
    writeln!(
        o,
        "pub fn randomize_with<__F: ::core::ops::FnOnce(&{vars_ty}, &mut ::rustrand::Problem)>(&mut self, __inline: __F) -> ::core::result::Result<(), ::rustrand::RandError> {{"
    )
    .unwrap();
    o.push_str("self.pre_randomize();\nlet mut __p = ::rustrand::Problem::new();\n");
    writeln!(o, "let __v = {vars_ty} {{").unwrap();
    for f in &fields {
        let mk = if f.rand == Some("randc") { "var_cyclic" } else { "var" };
        let is_rand = f.rand.is_some();
        match &f.ty {
            FTy::Scalar(t) => {
                let (lo, hi) = lo_hi(t);
                writeln!(
                    o,
                    "{n}: if {is_rand} && self.__rustrand.is_rand_on({n:?}) {{ __p.{mk}({n:?}, {lo}, {hi}) }} else {{ __p.state_var({n:?}, {lo}, {hi}, self.{n} as i128) }},",
                    n = f.name
                )
                .unwrap();
            }
            FTy::Array(t, _) => {
                let (lo, hi) = lo_hi(t);
                writeln!(
                    o,
                    "{n}: (0..self.{n}.len()).map(|__i| if {is_rand} && self.__rustrand.is_rand_on({n:?}) {{ __p.{mk}(format!(\"{n}[{{}}]\", __i), {lo}, {hi}) }} else {{ __p.state_var(format!(\"{n}[{{}}]\", __i), {lo}, {hi}, self.{n}[__i] as i128) }}).collect(),",
                    n = f.name
                )
                .unwrap();
            }
            FTy::Other => {}
        }
    }
    o.push_str("};\n");
    o.push_str("Self::__rustrand_constraints(&__v, &self.__rustrand, &mut __p);\n__inline(&__v, &mut __p);\n");
    o.push_str("let __sol = self.__rustrand.solve(&__p)?;\n");
    for f in &fields {
        match &f.ty {
            FTy::Scalar(t) => writeln!(
                o,
                "if let Some(__i) = __v.{n}.var_index() {{ self.{n} = {}; }}",
                writeback(t, "__sol[__i]"),
                n = f.name
            )
            .unwrap(),
            FTy::Array(t, _) => writeln!(
                o,
                "for (__k, __e) in __v.{n}.iter().enumerate() {{ if let Some(__i) = __e.var_index() {{ self.{n}[__k] = {}; }} }}",
                writeback(t, "__sol[__i]"),
                n = f.name
            )
            .unwrap(),
            FTy::Other => {}
        }
    }
    o.push_str("self.post_randomize();\nOk(())\n}\n");

    // constraints
    writeln!(
        o,
        "fn __rustrand_constraints(__v: &{vars_ty}, __st: &::rustrand::ClassState, __p: &mut ::rustrand::Problem) {{"
    )
    .unwrap();
    let mut known = HashSet::new();
    for f in &fields {
        if !matches!(f.ty, FTy::Other) {
            writeln!(o, "let {n} = __v.{n}.clone();", n = f.name).unwrap();
            known.insert(f.name.clone());
        }
    }
    let mut cg = Cg { known, loopvars: vec![], n: 0 };
    for (bname, items) in &blocks {
        writeln!(o, "if __st.constraint_on({bname:?}) {{ let __blk: &str = {bname:?}; let __g0: ::core::option::Option<::rustrand::Expr> = None;").unwrap();
        cg.items(items, "__g0", &mut o)?;
        o.push_str("}\n");
    }
    o.push_str("}\n");

    writeln!(o, "fn pre_randomize(&mut self) {{ {pre} }}").unwrap();
    writeln!(o, "fn post_randomize(&mut self) {{ {post} }}").unwrap();
    o.push_str(
        "pub fn rand_mode(&mut self, field: &str, on: bool) { self.__rustrand.set_rand_mode(field, on) }\n\
         pub fn constraint_mode(&mut self, block: &str, on: bool) { self.__rustrand.set_constraint_mode(block, on) }\n\
         pub fn srandom(&mut self, seed: u64) { self.__rustrand.srandom(seed) }\n\
         pub fn set_solver_mode(&mut self, m: ::rustrand::Mode) { self.__rustrand.mode = m }\n\
         pub fn last_stats(&self) -> &::rustrand::Stats { &self.__rustrand.last_stats }\n",
    );
    o.push_str("}\n");
    Ok(o)
}

/// Declare a randomizable class with SystemVerilog-style constraint blocks.
#[proc_macro]
pub fn randclass(input: TokenStream) -> TokenStream {
    match randclass_impl(input) {
        Ok(s) => s.parse().unwrap_or_else(|e| {
            compile_error(Error(Span::call_site(), format!("rustrand internal codegen error: {e}\n{s}")), true)
        }),
        Err(e) => compile_error(e, true),
    }
}

// ───────────────────────────── randomize_with! ─────────────────────

fn randomize_with_impl(input: TokenStream) -> R<String> {
    let toks = lex(input);
    let comma = toks.iter().position(|t| t.is_p(","));
    let Some(comma) = comma else {
        return Err(Error(Span::call_site(), "usage: randomize_with!(obj, |field, ...| { constraints })".into()));
    };
    let obj = tokens_text(&toks[..comma]);
    let mut p = Parser::new(toks[comma + 1..].to_vec(), Span::call_site());
    let mut params: Vec<String> = vec![];
    if p.eat_p("||") {
    } else if p.eat_p("|") {
        while !p.eat_p("|") {
            let (n, _) = p.ident()?;
            params.push(n);
            if !p.eat_p(",") {
                p.expect_p("|")?;
                break;
            }
        }
    }
    let (inner, sp, _) = p.group(Delimiter::Brace, "`{ constraints }`")?;
    let items = Parser::new(inner, sp).items()?;
    let mut o = String::new();
    writeln!(o, "({obj}).randomize_with(|__v, __p: &mut ::rustrand::Problem| {{").unwrap();
    for n in &params {
        writeln!(o, "#[allow(unused_variables)] let {n} = __v.{n}.clone();").unwrap();
    }
    o.push_str("let __blk: &str = \"inline\"; let __g0: ::core::option::Option<::rustrand::Expr> = None;\n");
    let mut cg = Cg { known: params.into_iter().collect(), loopvars: vec![], n: 0 };
    cg.items(&items, "__g0", &mut o)?;
    o.push_str("})");
    Ok(o)
}

/// `randomize_with!(obj, |a, b| { constraints })` — SV's
/// `obj.randomize() with { ... }`. Fields referenced in the block must be
/// listed (Rust-style explicit capture); other identifiers come from the
/// surrounding Rust scope. Returns `Result<(), rustrand::RandError>`.
#[proc_macro]
pub fn randomize_with(input: TokenStream) -> TokenStream {
    match randomize_with_impl(input) {
        Ok(s) => s.parse().unwrap_or_else(|e| {
            compile_error(Error(Span::call_site(), format!("rustrand internal codegen error: {e}")), false)
        }),
        Err(e) => compile_error(e, false),
    }
}
