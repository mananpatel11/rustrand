//! Small, dependency-free, seedable PRNG (xoshiro256**), plus a thread-local
//! "global" generator used to seed new objects, loosely mirroring
//! SystemVerilog's random stability model (each object owns its own RNG,
//! seeded from its parent thread's RNG at construction).

use std::cell::RefCell;

#[derive(Clone, Debug)]
pub struct Rng {
    s: [u64; 4],
}

fn splitmix64(x: &mut u64) -> u64 {
    *x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

impl Rng {
    pub fn new(seed: u64) -> Self {
        let mut x = seed;
        let s = [
            splitmix64(&mut x),
            splitmix64(&mut x),
            splitmix64(&mut x),
            splitmix64(&mut x),
        ];
        Rng { s }
    }

    pub fn next_u64(&mut self) -> u64 {
        let result = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }

    /// Uniform integer in [0, n). `n` must be > 0.
    pub fn below(&mut self, n: u128) -> u128 {
        assert!(n > 0);
        if n <= u64::MAX as u128 + 1 {
            if n == u64::MAX as u128 + 1 {
                return self.next_u64() as u128;
            }
            let n64 = n as u64;
            // rejection sampling to avoid modulo bias: reject the low
            // (2^64 mod n) values so the rest divide evenly into n buckets.
            let threshold = n64.wrapping_neg() % n64;
            loop {
                let r = self.next_u64();
                if r >= threshold {
                    return (r % n64) as u128;
                }
            }
        }
        loop {
            let r = ((self.next_u64() as u128) << 64) | self.next_u64() as u128;
            let zone = u128::MAX - (u128::MAX % n);
            if r < zone {
                return r % n;
            }
        }
    }

    /// Uniform integer in [lo, hi] (inclusive).
    pub fn range(&mut self, lo: i128, hi: i128) -> i128 {
        assert!(lo <= hi);
        let span = (hi as u128).wrapping_sub(lo as u128).wrapping_add(1);
        if span == 0 {
            // full 128-bit range
            return (((self.next_u64() as u128) << 64) | self.next_u64() as u128) as i128;
        }
        (lo as u128).wrapping_add(self.below(span)) as i128
    }

    /// Uniform float in [0, 1).
    pub fn f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / (1u64 << 53) as f64)
    }

    /// Derive an independent child generator (used to seed new objects).
    pub fn fork(&mut self) -> Rng {
        Rng::new(self.next_u64())
    }

    pub fn shuffle<T>(&mut self, v: &mut [T]) {
        for i in (1..v.len()).rev() {
            let j = self.below(i as u128 + 1) as usize;
            v.swap(i, j);
        }
    }
}

thread_local! {
    static GLOBAL: RefCell<Rng> = RefCell::new(Rng::new(1));
}

/// Seed the thread-global generator that seeds newly-constructed objects
/// (analogous to a simulator's `+ntb_random_seed` / `-sv_seed`).
pub fn set_global_seed(seed: u64) {
    GLOBAL.with(|g| *g.borrow_mut() = Rng::new(seed));
}

/// Fork a new generator off the thread-global one.
pub fn fork_global() -> Rng {
    GLOBAL.with(|g| g.borrow_mut().fork())
}
