//! An independent, deliberately naive reference model of the Memento filter,
//! mirroring the Lean model in `lean/`. It stores the multiset of abstract
//! entries and derives everything else from scratch:
//!
//! * an entry `(n, v, m)` records the low `n` bits `v` of a prefix hash and a
//!   memento `m`; it *covers* every key whose prefix hash agrees with `v` on
//!   those `n` bits and whose memento is `m`;
//! * queries are answered by brute force over the entries;
//! * `layout` computes the canonical physical table for the current number of
//!   quotient bits, which the real filter must reproduce bit for bit.

#![allow(dead_code)]

use memento_filter::internals::mix64;
use memento_filter::Dump;
use std::collections::BTreeMap;

/// SplitMix64, used to drive randomized tests.
#[derive(Clone)]
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform in `0..n` (`n > 0`).
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    pub fn chance(&mut self, num: u64, den: u64) -> bool {
        self.below(den) < num
    }
}

fn low(x: u64, n: u32) -> u64 {
    if n >= 64 {
        x
    } else {
        x & ((1u64 << n) - 1)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Entry {
    /// Number of known hash bits.
    pub n: u32,
    /// The low `n` bits of the prefix hash.
    pub v: u64,
    /// The memento.
    pub m: u64,
}

#[derive(Debug, Clone)]
pub struct Model {
    pub r: u32,
    pub f: u32,
    pub qbits: u32,
    pub seed: u64,
    pub max_range_probes: u64,
    pub entries: Vec<Entry>,
}

impl Model {
    pub fn new(r: u32, f: u32, qbits: u32, seed: u64, max_range_probes: u64) -> Self {
        Model {
            r,
            f,
            qbits,
            seed,
            max_range_probes,
            entries: Vec::new(),
        }
    }

    fn hash(&self, prefix: u64) -> u64 {
        mix64(prefix ^ self.seed)
    }

    fn mmask(&self) -> u64 {
        low(u64::MAX, self.r)
    }

    pub fn insert(&mut self, key: u64) {
        let n = self.qbits + self.f;
        let v = low(self.hash(key >> self.r), n);
        self.entries.push(Entry {
            n,
            v,
            m: key & self.mmask(),
        });
    }

    /// Removes the covering entry with the longest fingerprint, if any.
    pub fn remove(&mut self, key: u64) -> bool {
        let h = self.hash(key >> self.r);
        let m = key & self.mmask();
        let best = self
            .entries
            .iter()
            .enumerate()
            .filter(|(_, e)| e.m == m && low(h, e.n) == e.v)
            .max_by_key(|(_, e)| e.n)
            .map(|(i, _)| i);
        match best {
            Some(i) => {
                self.entries.swap_remove(i);
                true
            }
            None => false,
        }
    }

    pub fn can_expand(&self) -> bool {
        self.qbits + self.f < 64 && self.entries.iter().all(|e| e.n > self.qbits)
    }

    /// Expansion does not touch the entries: it only changes how many of
    /// their known bits are used as the quotient.
    pub fn expand(&mut self) {
        assert!(self.can_expand());
        self.qbits += 1;
    }

    pub fn probe(&self, prefix: u64, lo: u64, hi: u64) -> bool {
        let h = self.hash(prefix);
        self.entries
            .iter()
            .any(|e| low(h, e.n) == e.v && lo <= e.m && e.m <= hi)
    }

    pub fn may_contain(&self, key: u64) -> bool {
        let m = key & self.mmask();
        self.probe(key >> self.r, m, m)
    }

    pub fn may_contain_range(&self, lo: u64, hi: u64) -> bool {
        if lo > hi {
            return false;
        }
        let (p_lo, p_hi) = (lo >> self.r, hi >> self.r);
        let mm = self.mmask();
        if p_lo == p_hi {
            return self.probe(p_lo, lo & mm, hi & mm);
        }
        if p_hi - p_lo >= self.max_range_probes {
            return !self.entries.is_empty();
        }
        (p_lo..=p_hi).any(|p| {
            let a = if p == p_lo { lo & mm } else { 0 };
            let b = if p == p_hi { hi & mm } else { mm };
            self.probe(p, a, b)
        })
    }

    /// Slot encoding of one keepsake box, written without any bit tricks.
    fn encode_box(&self, phi: u64, ms: &[u64]) -> Vec<u64> {
        let (r, w) = (self.r as usize, (self.f + 1 + self.r) as usize);
        let k = ms.len();
        let head = |m: u64| (phi << r) | m;
        if k == 1 {
            return vec![head(ms[0])];
        }
        if k == 2 && ms[0] < ms[1] {
            return vec![head(ms[0]), ms[1]];
        }
        let mut out = vec![head(ms[k - 1]), ms[0]];
        let big = self.mmask();
        let mut cells = Vec::new();
        let mut c = (k - 2) as u64;
        while c >= big {
            cells.push(big);
            c -= big;
        }
        cells.push(c);
        cells.extend_from_slice(&ms[1..k - 1]);
        let mut bits: Vec<bool> = Vec::new();
        for cell in cells {
            for i in 0..r {
                bits.push((cell >> i) & 1 == 1);
            }
        }
        while !bits.len().is_multiple_of(w) {
            bits.push(false);
        }
        for chunk in bits.chunks(w) {
            out.push(
                chunk
                    .iter()
                    .enumerate()
                    .fold(0u64, |acc, (i, &b)| acc | ((b as u64) << i)),
            );
        }
        out
    }

    /// The canonical physical table for the current state.
    pub fn layout(&self) -> Dump {
        let mut boxes: BTreeMap<(usize, u64), Vec<u64>> = BTreeMap::new();
        for e in &self.entries {
            assert!(e.n >= self.qbits && e.n <= self.qbits + self.f);
            let q = low(e.v, self.qbits) as usize;
            let bits = if self.qbits >= 64 {
                0
            } else {
                e.v >> self.qbits
            };
            let age = self.f - (e.n - self.qbits);
            let phi = ((bits << 1) | 1) << age;
            boxes.entry((q, phi)).or_default().push(e.m);
        }
        let mut occupieds = Vec::new();
        let mut runends = Vec::new();
        let mut slots: Vec<u64> = Vec::new();
        let mut current: Option<usize> = None;
        for ((q, phi), mut ms) in boxes {
            ms.sort_unstable();
            if current != Some(q) {
                if current.is_some() {
                    runends.push(slots.len() - 1);
                }
                current = Some(q);
                occupieds.push(q);
                while slots.len() < q {
                    slots.push(0);
                }
            }
            slots.extend(self.encode_box(phi, &ms));
        }
        if current.is_some() {
            runends.push(slots.len() - 1);
        }
        Dump {
            quotient_bits: self.qbits,
            occupieds,
            runends,
            slots,
        }
    }
}
