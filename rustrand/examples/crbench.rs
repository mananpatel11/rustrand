//! rustrand port of bench/SPEC.md. Prints one JSON line per case.
//!     cargo run --release -p rustrand --example crbench -- <fast|uniform> [N] [cap_s]
use rustrand::{randclass, Mode};
use std::time::Instant;

randclass! { pub struct B1 { pub rand s: bool, pub rand d: u32 }
    constraint c { s -> d == 0; } constraint o { solve s before d; } }
randclass! { pub struct B2 { pub rand x: u8, pub rand y: u8 }
    constraint c { x < 4; (x == 0) -> (y == 0); } }
randclass! { pub struct B3 { pub rand k: u8 }
    constraint c { k dist { 0 := 1, 1 := 3, [2:3] :/ 4 }; } }
randclass! { pub struct B4 { pub rand d: [u8; 8] }
    constraint c { foreach (d[i]) { d[i] < 100; if (i > 0) d[i] >= d[i-1]; } d.sum() < 400; } }
randclass! { pub struct B5 { pub rand b: [u8; 64] }
    constraint c { foreach (b[i]) { b[i] < 2; if (i % 8 != 0) b[i] != b[i-1]; if (i >= 8) b[i] != b[i-8]; } } }
randclass! { pub struct B6 { pub rand x: u16, pub rand y: u16, pub rand z: u32 }
    constraint c { z == 0x6161; x * y == z; x < z; y < z; x < y; } }
randclass! { pub struct B7 { pub rand a: [u8; 16] }
    constraint c { foreach (a[i]) a[i] < 16; unique { a }; } }
randclass! { pub struct B8 { pub rand op: u8, pub rand rd: u8, pub rand rs: u8, pub rand rt: u8, pub rand imm: u16 }
    // 0..9 ALU, 10..14 LOAD-ish(0..4 => lw variants), op classes: [0:9] alu, [10:11] load, [12:13] store, [14:15] branch
    constraint c_op { op dist { [0:9] :/ 50, [10:11] :/ 20, [12:13] :/ 15, [14:15] :/ 15 }; }
    constraint c_reg { rd inside {[1:8]}; rs inside {[0:8], 28}; rt inside {[0:8]}; }
    constraint c_mem { (op >= 10 && op <= 13) -> (rs == 28 && imm % 4 == 0 && imm < 256); (op < 10 || op > 13) -> rs != 28; }
    constraint c_br  { (op >= 14) -> imm < 8; } }
randclass! { pub struct B9 { pub rand addr: u32 }
    constraint c { addr % 4096 == 0; addr inside { [0x10000000:0x1FFFFFFF], [0x80000000:0x8FFFFFFF] }; } }

macro_rules! run {
    ($name:expr, $ty:ty, $mode:expr, $n:expr, $cap:expr, |$o:ident| $legal:expr, |$p:ident| $acc:expr, $fin:expr) => {{
        let mut $o = <$ty>::default();
        $o.srandom(12345);
        $o.set_solver_mode($mode);
        let mut fail = 0u64; let mut n = 0u64; let mut acc = 0f64;
        let mut hist = [0u64; 4];
        // warm-up: the first call (BDD build, Z3 start, ...) is reported separately
        let tb = Instant::now();
        let _ = $o.randomize();
        let first_us = tb.elapsed().as_secs_f64() * 1e6;
        let first_nodes = $o.last_stats().bdd_nodes;
        let t = Instant::now();
        while n < $n && t.elapsed().as_secs_f64() < $cap {
            n += 1;
            if $o.randomize().is_err() || !($legal) { fail += 1; continue; }
            let $p = &$o;
            let v: f64 = $acc;
            acc += v;
            if v >= 0.0 && v < 4.0 { hist[v as usize] += 1; }
        }
        let us = t.elapsed().as_secs_f64() * 1e6 / n as f64;
        let st = $o.last_stats();
        let eng = if st.smt_parts > 0 { "smt" } else if st.search_parts > 0 && st.bdd_parts > 0 { "bdd+search" } else if st.search_parts > 0 { "search" } else if st.bdd_parts > 0 { "bdd" } else { "search" };

        let ok = (n - fail).max(1) as f64;
        let metric: f64 = $fin(acc / ok, &hist, ok);
        println!("{{\"tool\":\"rustrand-{}\",\"bench\":\"{}\",\"n\":{},\"us\":{:.2},\"fail\":{},\"metric\":{:.5},\"engine\":\"{}\",\"bdd_nodes\":{},\"first_us\":{:.0}}}",
            match $mode { Mode::Fast => "fast", Mode::Uniform => "uniform", Mode::Hybrid => "hybrid" }, $name, n, us, fail, metric,
            if $mode == Mode::Hybrid { eng } else { "search" }, first_nodes, first_us);
    }};
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = match a.get(1).map(|s| s.as_str()) { Some("fast") => Mode::Fast, Some("hybrid") => Mode::Hybrid, _ => Mode::Uniform };
    let n: u64 = a.get(2).and_then(|s| s.parse().ok()).unwrap_or(5000);
    let cap: f64 = a.get(3).and_then(|s| s.parse().ok()).unwrap_or(20.0);
    let mean = |m: f64, _: &[u64; 4], _: f64| m;
    run!("B1", B1, mode, n, cap, |o| !o.s || o.d == 0, |p| p.s as u8 as f64, mean);
    run!("B2", B2, mode, n, cap, |o| o.x < 4 && (o.x != 0 || o.y == 0), |p| (p.x == 0) as u8 as f64, mean);
    run!("B3", B3, mode, n, cap, |o| o.k <= 3, |p| p.k as f64, |_m, h: &[u64; 4], ok: f64| {
        let e = [0.125, 0.375, 0.25, 0.25];
        (0..4).map(|i| (h[i] as f64 / ok - e[i]).abs()).fold(0.0, f64::max) });
    run!("B4", B4, mode, n, cap, |o| o.d.windows(2).all(|w| w[0] <= w[1]) && o.d.iter().all(|&x| x < 100) && o.d.iter().map(|&x| x as u32).sum::<u32>() < 400, |p| p.d[0] as f64, mean);
    run!("B5", B5, mode, n, cap, |o| (0..64).all(|i| o.b[i] < 2 && (i % 8 == 0 || o.b[i] != o.b[i-1]) && (i < 8 || o.b[i] != o.b[i-8])), |p| p.b[0] as f64, mean);
    run!("B6", B6, mode, n, cap, |o| o.x == 97 && o.y == 257 && o.z == 0x6161, |_p| 1.0, mean);
    run!("B7", B7, mode, n, cap, |o| { let mut s = o.a; s.sort(); s.iter().enumerate().all(|(i, &v)| v as usize == i) }, |p| (p.a[0] == 0) as u8 as f64, mean);
    run!("B8", B8, mode, n, cap, |o| o.op <= 15 && (1..=8).contains(&o.rd) && (o.rs <= 8 || o.rs == 28) && o.rt <= 8
        && (!(10..=13).contains(&o.op) || (o.rs == 28 && o.imm % 4 == 0 && o.imm < 256))
        && ((10..=13).contains(&o.op) || o.rs != 28) && (o.op < 14 || o.imm < 8), |p| (p.op >= 10 && p.op <= 11) as u8 as f64, mean);
    run!("B9", B9, mode, n, cap, |o| o.addr % 4096 == 0 && ((0x10000000..=0x1FFFFFFF).contains(&o.addr) || (0x80000000..=0x8FFFFFFF).contains(&o.addr)), |p| (p.addr < 0x80000000) as u8 as f64, mean);
}
