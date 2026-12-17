//! Sorted, disjoint, inclusive integer interval sets. Used to narrow a
//! variable's domain before sampling, so that e.g. `addr < 64` on a 32-bit
//! field is sampled from 64 values instead of rejection-sampling 2^32.

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntervalSet {
    pub iv: Vec<(i128, i128)>,
}

impl IntervalSet {
    pub fn empty() -> Self {
        IntervalSet { iv: vec![] }
    }
    pub fn range(lo: i128, hi: i128) -> Self {
        if lo > hi {
            Self::empty()
        } else {
            IntervalSet { iv: vec![(lo, hi)] }
        }
    }
    pub fn point(v: i128) -> Self {
        Self::range(v, v)
    }
    pub fn from_ranges(mut r: Vec<(i128, i128)>) -> Self {
        r.retain(|(a, b)| a <= b);
        r.sort();
        let mut out: Vec<(i128, i128)> = Vec::with_capacity(r.len());
        for (a, b) in r {
            if let Some(last) = out.last_mut() {
                if a <= last.1.saturating_add(1) {
                    if b > last.1 {
                        last.1 = b;
                    }
                    continue;
                }
            }
            out.push((a, b));
        }
        IntervalSet { iv: out }
    }
    pub fn is_empty(&self) -> bool {
        self.iv.is_empty()
    }
    /// Number of values (saturating).
    pub fn size(&self) -> u128 {
        let mut s: u128 = 0;
        for &(a, b) in &self.iv {
            s = s.saturating_add((b as u128).wrapping_sub(a as u128).wrapping_add(1));
        }
        s
    }
    pub fn contains(&self, v: i128) -> bool {
        self.iv.iter().any(|&(a, b)| a <= v && v <= b)
    }
    pub fn intersect(&self, o: &IntervalSet) -> IntervalSet {
        let mut out = vec![];
        let (mut i, mut j) = (0, 0);
        while i < self.iv.len() && j < o.iv.len() {
            let (a1, b1) = self.iv[i];
            let (a2, b2) = o.iv[j];
            let lo = a1.max(a2);
            let hi = b1.min(b2);
            if lo <= hi {
                out.push((lo, hi));
            }
            if b1 < b2 {
                i += 1;
            } else {
                j += 1;
            }
        }
        IntervalSet { iv: out }
    }
    pub fn union(&self, o: &IntervalSet) -> IntervalSet {
        let mut r = self.iv.clone();
        r.extend_from_slice(&o.iv);
        Self::from_ranges(r)
    }
    /// Complement within [lo, hi].
    pub fn complement(&self, lo: i128, hi: i128) -> IntervalSet {
        let mut out = vec![];
        let mut cur = lo;
        for &(a, b) in &self.iv {
            if b < cur {
                continue;
            }
            if a > hi {
                break;
            }
            if a > cur {
                out.push((cur, a - 1));
            }
            if b >= hi {
                return IntervalSet { iv: out };
            }
            cur = b + 1;
        }
        if cur <= hi {
            out.push((cur, hi));
        }
        IntervalSet { iv: out }
    }
    /// The k-th value (0-based) in ascending order.
    pub fn nth(&self, mut k: u128) -> Option<i128> {
        for &(a, b) in &self.iv {
            let n = (b as u128).wrapping_sub(a as u128).wrapping_add(1);
            if k < n {
                return Some((a as u128).wrapping_add(k) as i128);
            }
            k -= n;
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn basic_ops() {
        let a = IntervalSet::from_ranges(vec![(0, 10), (20, 30)]);
        let b = IntervalSet::range(5, 25);
        assert_eq!(a.intersect(&b).iv, vec![(5, 10), (20, 25)]);
        assert_eq!(a.complement(0, 40).iv, vec![(11, 19), (31, 40)]);
        assert_eq!(a.size(), 22);
        assert_eq!(a.nth(11), Some(20));
        assert_eq!(IntervalSet::from_ranges(vec![(0, 3), (4, 6)]).iv, vec![(0, 6)]);
    }
}
