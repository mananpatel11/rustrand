use rustrand::{randclass, randomize_with, Mode, RandError};
use std::collections::{HashMap, HashSet};

const LIMIT: u32 = 0x1100;

randclass! {
    pub struct BusTxn {
        pub rand  addr: u32,
        pub rand  len:  u8,
        pub randc id:   u8,
        pub rand  kind: u8,
        pub rand  write: bool,
        pub       tag: u16,
    }
    constraint c_addr  { addr % 4 == 0; addr inside { [0x1000:0x1FFF], [0x8000:0x8FFF] }; }
    constraint c_len   { len inside {1, 2, 4, 8}; (kind == 0) -> (len == 1); }
    constraint c_soft  { soft len == 4; }
    constraint c_kind  { kind dist { 0 := 1, 1 := 3, [2:3] :/ 4 }; }
    constraint c_id    { id < 16; }
    constraint c_write { if (write) { addr < 0x8000; } else { len <= 4; } }
}

#[test]
fn hard_constraints_always_hold() {
    rustrand::set_global_seed(7);
    let mut t = BusTxn::default();
    for _ in 0..2000 {
        t.randomize().unwrap();
        assert_eq!(t.addr % 4, 0);
        assert!((0x1000..=0x1FFF).contains(&t.addr) || (0x8000..=0x8FFF).contains(&t.addr));
        assert!([1, 2, 4, 8].contains(&t.len));
        if t.kind == 0 { assert_eq!(t.len, 1); }
        assert!(t.kind <= 3);
        assert!(t.id < 16);
        if t.write { assert!(t.addr < 0x8000) } else { assert!(t.len <= 4) }
    }
}

#[test]
fn soft_constraint_wins_unless_overridden() {
    let mut t = BusTxn::default();
    t.srandom(1);
    let mut lens = HashMap::new();
    for _ in 0..500 {
        t.randomize().unwrap();
        *lens.entry(t.len).or_insert(0) += 1;
    }
    // kind==0 forces len==1 and overrides the soft constraint; otherwise 4.
    assert!(lens.keys().all(|&l| l == 1 || l == 4), "{lens:?}");
    // Inline hard constraint beats the soft one.
    randomize_with!(t, |len, kind| { len == 8; kind != 0; }).unwrap();
    assert_eq!(t.len, 8);
    assert!(t.last_stats().soft_dropped.contains(&"c_soft".to_string()));
}

#[test]
fn dist_weights_are_respected() {
    let mut t = BusTxn::default();
    t.srandom(3);
    t.constraint_mode("c_soft", false);
    let mut k = [0u32; 4];
    let n = 8000;
    for _ in 0..n {
        t.randomize().unwrap();
        k[t.kind as usize] += 1;
    }
    // weights 1 : 3 : 2 : 2  (":/ 4" splits 4 across two values)
    let exp = [1.0 / 8.0, 3.0 / 8.0, 2.0 / 8.0, 2.0 / 8.0];
    for i in 0..4 {
        let f = k[i] as f64 / n as f64;
        assert!((f - exp[i]).abs() < 0.02, "kind {i}: {f} vs {}", exp[i]);
    }
}

#[test]
fn randc_cycles_through_all_values() {
    let mut t = BusTxn::default();
    t.srandom(11);
    for _cycle in 0..3 {
        let mut seen = HashSet::new();
        for _ in 0..16 {
            t.randomize().unwrap();
            assert!(seen.insert(t.id), "randc repeated {} within a cycle", t.id);
        }
        assert_eq!(seen.len(), 16);
    }
}

#[test]
fn inline_constraints_with_rust_locals() {
    let mut t = BusTxn::default();
    let lim = LIMIT;
    for _ in 0..200 {
        randomize_with!(t, |addr| { addr < lim; }).unwrap();
        assert!(t.addr < LIMIT && t.addr >= 0x1000);
    }
}

#[test]
fn rand_mode_and_constraint_mode() {
    let mut t = BusTxn::default();
    t.addr = 0x8004;
    t.rand_mode("addr", false);
    for _ in 0..100 {
        t.randomize().unwrap();
        assert_eq!(t.addr, 0x8004);
        assert!(!t.write, "write=1 requires addr<0x8000, addr is frozen at 0x8004");
    }
    t.rand_mode("addr", true);
    t.constraint_mode("c_addr", false);
    let mut odd = false;
    for _ in 0..200 {
        t.randomize().unwrap();
        odd |= t.addr % 4 != 0;
    }
    assert!(odd, "alignment constraint was disabled, expected unaligned addresses");
}

#[test]
fn unsat_reports_conflicting_blocks() {
    let mut t = BusTxn::default();
    let r = randomize_with!(t, |len| { len > 8; });
    match r {
        Err(RandError::Unsat { blocks }) => {
            assert!(blocks.contains(&"c_len".to_string()), "{blocks:?}");
            assert!(blocks.contains(&"inline".to_string()), "{blocks:?}");
            assert!(!blocks.contains(&"c_addr".to_string()), "{blocks:?}");
        }
        other => panic!("expected Unsat, got {other:?}"),
    }
}

randclass! {
    pub struct Packet {
        pub rand len: u8,
        pub rand data: [u8; 8],
        pub rand ids: [u8; 4],
    }
    constraint c_len  { len inside {[1:8]}; }
    constraint c_data { foreach (data[i]) { if (i > 0) data[i] >= data[i-1]; data[i] < 100; } }
    constraint c_sum  { data.sum() < 400; }
    constraint c_ids  { unique { ids }; foreach (ids[i]) ids[i] < 4; }
}

#[test]
fn arrays_foreach_unique_sum() {
    let mut p = Packet::default();
    p.srandom(5);
    for _ in 0..300 {
        p.randomize().unwrap();
        assert!(p.data.windows(2).all(|w| w[0] <= w[1]), "{:?}", p.data);
        assert!(p.data.iter().all(|&d| d < 100));
        assert!(p.data.iter().map(|&d| d as u32).sum::<u32>() < 400);
        let s: HashSet<_> = p.ids.iter().collect();
        assert_eq!(s.len(), 4);
    }
}

randclass! {
    pub struct Pair {
        pub rand s: bool,
        pub rand d: u32,
    }
    constraint c { s -> d == 0; }
    constraint order { solve s before d; }
}

#[test]
fn solve_before_changes_distribution() {
    // Classic LRM 18.5.10 example. Without solve-before, s==1 has
    // probability 1/(2^32+1). With it, s is picked first: ~50%.
    let mut p = Pair::default();
    p.srandom(9);
    let n = 4000;
    let mut ones = 0;
    for _ in 0..n {
        p.randomize().unwrap();
        if p.s { assert_eq!(p.d, 0); ones += 1; }
    }
    let f = ones as f64 / n as f64;
    assert!((f - 0.5).abs() < 0.05, "with solve-before: {f}");

    p.constraint_mode("order", false);
    let mut ones = 0;
    for _ in 0..n {
        p.randomize().unwrap();
        if p.s { ones += 1; }
    }
    assert!(ones <= 1, "uniform mode without solve-before: s=1 {ones} times");

    // Fast mode (per-variable uniform) behaves like solve-before here.
    p.set_solver_mode(Mode::Fast);
    let mut ones = 0;
    for _ in 0..n {
        p.randomize().unwrap();
        if p.s { ones += 1; }
    }
    assert!(ones > n / 4, "fast mode: s=1 {ones} times");
}

randclass! {
    pub struct Hooks {
        pub rand a: u8,
        pub      parity: bool,
        pub      calls: u32,
    }
    constraint c { a < 10; }
    pre_randomize { self.calls += 1; }
    post_randomize { self.parity = self.a.count_ones() % 2 == 1; }
}

#[test]
fn pre_post_hooks() {
    let mut h = Hooks::default();
    h.randomize().unwrap();
    h.randomize().unwrap();
    assert_eq!(h.calls, 2);
    assert_eq!(h.parity, h.a.count_ones() % 2 == 1);
}

// ---------------- hybrid engine ----------------

randclass! {
    pub struct Factor { pub rand x: u16, pub rand y: u16, pub rand z: u32 }
    constraint c { z == 0x6161; x * y == z; x < z; y < z; x < y; }
}

#[test]
fn hybrid_solves_nonlinear_with_smt_or_search() {
    let mut f = Factor::default();
    for _ in 0..5 {
        f.randomize().unwrap();
        assert_eq!((f.x, f.y, f.z), (97, 257, 0x6161));
    }
}

randclass! {
    pub struct Imp { pub rand x: u8, pub rand y: u8 }
    constraint c { x < 4; (x == 0) -> (y == 0); }
}

#[test]
fn hybrid_bdd_is_uniform_over_joint_space() {
    let mut o = Imp::default();
    o.srandom(77);
    let n = 40_000;
    let mut zero = 0;
    for _ in 0..n {
        o.randomize().unwrap();
        zero += (o.x == 0) as u32;
    }
    assert!(o.last_stats().bdd_parts == 1, "{:?}", o.last_stats());
    // expected n/769 = 52; Fast-style per-variable sampling would give ~10000
    assert!((20..=100).contains(&zero), "P(x==0)*n = {zero}");
}

randclass! {
    pub struct TwoParts { pub rand a: u8, pub rand b: u8, pub rand c: u8, pub rand d: u32 }
    constraint c1 { a < b; }
    constraint c2 { c % 3 == 1; d < 1000; }
}

#[test]
fn hybrid_partitions_independent_constraints() {
    let mut o = TwoParts::default();
    for _ in 0..200 {
        o.randomize().unwrap();
        assert!(o.a < o.b && o.c % 3 == 1 && o.d < 1000);
    }
    let s = o.last_stats();
    // {a,b} -> BDD; {c} has % by 3 (not a power of two) -> search; {d} -> BDD
    assert_eq!(s.bdd_parts + s.search_parts + s.smt_parts, 3, "{s:?}");
    assert!(s.cache_hits >= 1, "{s:?}");
}
