//! "A solver finds *a* solution; a constrained-random solver must find a
//! *random* one." This example measures how solving strategy changes the
//! distribution of results, against exact answers computed independently.
//!
//!     cargo run --release -p rustrand --example distribution

use rustrand::{randclass, Mode};
use std::time::Instant;

randclass! {
    pub struct Implied {
        pub rand x: u8,
        pub rand y: u8,
    }
    constraint c { x < 4; (x == 0) -> (y == 0); }
    constraint order { solve x before y; }
}

randclass! {
    pub struct Sorted {
        pub rand data: [u8; 8],
    }
    constraint c_data { foreach (data[i]) { if (i > 0) data[i] >= data[i-1]; data[i] < 100; } }
    constraint c_sum  { data.sum() < 400; }
}

/// Exact E[data[0]] over all nondecreasing 8-tuples in [0,99] with sum < 400.
fn exact_sorted_mean() -> (f64, f64) {
    // ways[pos][last][sum] = number of ways to fill positions pos..8 given
    // previous value `last` and running sum `sum`.
    const N: usize = 8;
    const V: usize = 100;
    const S: usize = 400;
    let mut ways = vec![vec![vec![0f64; S]; V]; N + 1];
    for last in 0..V {
        for s in 0..S {
            ways[N][last][s] = 1.0;
        }
    }
    for pos in (1..N).rev() {
        for last in 0..V {
            for s in 0..S {
                let mut t = 0.0;
                for v in last..V {
                    if s + v < S {
                        t += ways[pos + 1][v][s + v];
                    }
                }
                ways[pos][last][s] = t;
            }
        }
    }
    let (mut total, mut wsum) = (0.0, 0.0);
    for v in 0..V {
        let w = ways[1][v][v];
        total += w;
        wsum += w * v as f64;
    }
    (wsum / total, total)
}

fn main() {
    let n = 20_000;
    println!("== 1. implication: x < 4, (x == 0) -> (y == 0)   [x: u8, y: u8]");
    println!("   769 legal (x,y) pairs; only one has x == 0.\n");
    println!("   {:<38} {:>10} {:>10}", "strategy", "P(x==0)", "expected");
    for (label, mode, before, exp) in [
        ("Uniform over solutions (LRM default)", Mode::Uniform, false, 1.0 / 769.0),
        ("Fast: each var uniform, in order", Mode::Fast, false, 0.25),
        ("Uniform + `solve x before y`", Mode::Uniform, true, 0.25),
    ] {
        let mut o = Implied::default();
        o.srandom(42);
        o.set_solver_mode(mode);
        o.constraint_mode("order", before);
        let mut hits = 0;
        for _ in 0..n {
            o.randomize().unwrap();
            if o.x == 0 {
                hits += 1;
            }
        }
        println!("   {:<38} {:>9.2}% {:>9.2}%", label, 100.0 * hits as f64 / n as f64, 100.0 * exp);
    }

    let (exact, count) = exact_sorted_mean();
    println!("\n== 2. sorted array: 8 x u8, nondecreasing, each < 100, sum < 400");
    println!("   {count:.3e} legal arrays; exact E[data[0]] = {exact:.2}\n");
    println!("   {:<38} {:>10} {:>12} {:>10}", "strategy", "E[data[0]]", "us/randomize", "fallbacks");
    let n = 5_000;
    for (label, mode) in [("Uniform (capped counting)", Mode::Uniform), ("Fast", Mode::Fast)] {
        let mut o = Sorted::default();
        o.srandom(7);
        o.set_solver_mode(mode);
        let mut sum = 0u64;
        let mut fb = 0u64;
        let t = Instant::now();
        for _ in 0..n {
            o.randomize().unwrap();
            sum += o.data[0] as u64;
            fb += o.last_stats().uniform_fallbacks;
        }
        let us = t.elapsed().as_micros() as f64 / n as f64;
        println!(
            "   {:<38} {:>10.2} {:>12.1} {:>10.1}",
            label,
            sum as f64 / n as f64,
            us,
            fb as f64 / n as f64
        );
    }
    println!("\n   Both strategies are biased toward large data[0] here: exact uniform");
    println!("   sampling of a 10^11-solution space needs BDD/#SAT-style counting.");
}
