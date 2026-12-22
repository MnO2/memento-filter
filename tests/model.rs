//! Randomized comparison of the filter against the naive reference model.
//!
//! The model characterizes the filter *exactly*: both its answers (including
//! which queries are false positives) and its physical table. Every test here
//! therefore checks equality, not just the absence of false negatives.

mod common;

use common::{Model, Rng};
use memento_filter::{Error, MementoFilter};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug)]
enum Dist {
    /// Uniform over all 64-bit keys: almost every partition holds one key.
    Sparse,
    /// A handful of partitions with uniformly random mementos: big boxes.
    Clustered(u64),
    /// A small contiguous key universe: duplicates and full partitions.
    Dense(u64),
}

struct Harness {
    filter: MementoFilter,
    model: Model,
    live: Vec<u64>,
    counts: BTreeMap<u64, usize>,
    rng: Rng,
    dist: Dist,
    base: u64,
    auto_expand: bool,
    label: String,
}

const MAX_RANGE_PROBES: u64 = 12;

impl Harness {
    fn new(seed: u64, r: u32, f: u32, qbits: u32, dist: Dist, auto_expand: bool) -> Self {
        let hash_seed = seed.wrapping_mul(0xA24B_AED4_963E_E407) ^ 0x5555;
        let filter = MementoFilter::builder()
            .quotient_bits(qbits)
            .fingerprint_bits(f)
            .memento_bits(r)
            .seed(hash_seed)
            .auto_expand(auto_expand)
            .max_range_probes(MAX_RANGE_PROBES)
            .build()
            .unwrap();
        let mut rng = Rng(seed);
        let base = match dist {
            Dist::Sparse => 0,
            _ => (rng.next() >> 1) & !((1u64 << r) - 1),
        };
        Harness {
            filter,
            model: Model::new(r, f, qbits, hash_seed, MAX_RANGE_PROBES),
            live: Vec::new(),
            counts: BTreeMap::new(),
            rng,
            dist,
            base,
            auto_expand,
            label: format!("seed={seed} r={r} f={f} q={qbits} dist={dist:?} auto={auto_expand}"),
        }
    }

    fn key(&mut self) -> u64 {
        let r = self.model.r;
        match self.dist {
            Dist::Sparse => self.rng.next(),
            Dist::Clustered(prefixes) => {
                let p = self.rng.below(prefixes);
                self.base.wrapping_add(p << r) | (self.rng.next() & ((1u64 << r) - 1))
            }
            Dist::Dense(universe) => self.base.wrapping_add(self.rng.below(universe)),
        }
    }

    fn sync_expansions(&mut self) {
        while self.model.qbits < self.filter.quotient_bits() {
            self.model.expand();
        }
        assert_eq!(
            self.model.qbits,
            self.filter.quotient_bits(),
            "{}",
            self.label
        );
    }

    fn insert(&mut self, key: u64) {
        let before = self.filter.len();
        match self.filter.insert(key) {
            Ok(()) => {
                self.sync_expansions();
                self.model.insert(key);
                self.live.push(key);
                *self.counts.entry(key).or_default() += 1;
                assert_eq!(self.filter.len(), before + 1);
            }
            Err(Error::Full) => {
                // A failed insert may still have expanded the table, but must
                // not have changed its contents.
                self.sync_expansions();
                assert_eq!(self.filter.len(), before);
                if self.auto_expand {
                    assert!(
                        !self.model.can_expand(),
                        "{}: Full although the table can expand",
                        self.label
                    );
                }
                self.check_state();
            }
            Err(e) => panic!("{}: unexpected insert error {e}", self.label),
        }
    }

    fn remove_live(&mut self) {
        if self.live.is_empty() {
            return;
        }
        let i = self.rng.below(self.live.len() as u64) as usize;
        let key = self.live.swap_remove(i);
        let c = self.counts.get_mut(&key).unwrap();
        *c -= 1;
        if *c == 0 {
            self.counts.remove(&key);
        }
        assert!(
            self.filter.remove(key),
            "{}: live key {key:#x} not removed",
            self.label
        );
        assert!(self.model.remove(key));
    }

    fn remove_absent(&mut self) {
        let key = self.key();
        // Removing a key that some entry covers would (by design) remove that
        // entry; only exercise the "nothing to remove" path here.
        if !self.model.may_contain(key) {
            assert!(!self.filter.remove(key), "{}", self.label);
        }
    }

    fn expand(&mut self) {
        match self.filter.expand() {
            Ok(()) => {
                assert!(self.model.can_expand(), "{}", self.label);
                self.model.expand();
            }
            Err(Error::FingerprintExhausted) => {
                assert!(
                    self.model.entries.iter().any(|e| e.n == self.model.qbits),
                    "{}",
                    self.label
                )
            }
            Err(Error::QuotientLimit) => assert!(self.model.qbits + self.model.f >= 64),
            Err(Error::Full) => {}
            Err(e) => panic!("{}: unexpected expand error {e}", self.label),
        }
        self.sync_expansions();
    }

    fn query_point(&mut self) {
        let key = match self.rng.below(4) {
            0 if !self.live.is_empty() => {
                self.live[self.rng.below(self.live.len() as u64) as usize]
            }
            1 if !self.live.is_empty() => {
                let k = self.live[self.rng.below(self.live.len() as u64) as usize];
                let span = 2u64 << self.model.r.min(20);
                k.wrapping_add(self.rng.below(span)).wrapping_sub(span / 2)
            }
            2 => self.rng.next(),
            _ => self.key(),
        };
        let got = self.filter.may_contain(key);
        assert_eq!(
            got,
            self.model.may_contain(key),
            "{}: point {key:#x}",
            self.label
        );
        if self.counts.contains_key(&key) {
            assert!(got, "{}: false negative for {key:#x}", self.label);
        }
    }

    fn query_range(&mut self) {
        let part = 1u64 << self.model.r.min(40);
        let anchor = match self.rng.below(3) {
            0 if !self.live.is_empty() => {
                self.live[self.rng.below(self.live.len() as u64) as usize]
            }
            1 => self.rng.next(),
            _ => self.key(),
        };
        let lo = anchor
            .wrapping_add(self.rng.below(2 * part))
            .wrapping_sub(part);
        let len = match self.rng.below(10) {
            0 => 0,
            1..=4 => self.rng.below(part),
            5..=6 => self.rng.below(2 * part) + part / 2,
            7..=8 => self.rng.below(8 * part),
            _ => self.rng.next() >> self.rng.below(40),
        };
        let hi = lo.saturating_add(len);
        let got = self.filter.may_contain_range(lo, hi);
        assert_eq!(
            got,
            self.model.may_contain_range(lo, hi),
            "{}: range [{lo:#x}, {hi:#x}]",
            self.label
        );
        if self.counts.range(lo..=hi).next().is_some() {
            assert!(got, "{}: false negative for [{lo:#x}, {hi:#x}]", self.label);
        }
        if self.rng.chance(1, 8) {
            assert!(!self.filter.may_contain_range(hi.max(1), hi.max(1) - 1));
        }
    }

    fn check_state(&self) {
        if let Err(e) = self.filter.check_invariants() {
            panic!("{}: invariant violated: {e}", self.label);
        }
        assert_eq!(
            self.filter.len(),
            self.model.entries.len(),
            "{}",
            self.label
        );
        let (got, want) = (self.filter.dump(), self.model.layout());
        assert_eq!(
            got, want,
            "{}: table differs from the canonical layout",
            self.label
        );
    }

    fn run(&mut self, ops: usize, check_every: usize) {
        for step in 0..ops {
            // Fill up first, then churn, with an occasional drain.
            let phase = (step * 4 / ops.max(1)) % 4;
            let insert_weight = match phase {
                0 => 80,
                1 => 50,
                2 => 20,
                _ => 55,
            };
            let roll = self.rng.below(100);
            if roll < insert_weight {
                let key = if !self.live.is_empty() && self.rng.chance(1, 12) {
                    self.live[self.rng.below(self.live.len() as u64) as usize]
                } else {
                    self.key()
                };
                self.insert(key);
            } else if roll < 92 {
                self.remove_live();
            } else if roll < 97 {
                self.remove_absent();
            } else if !self.auto_expand && self.rng.chance(1, 6) {
                self.expand();
            }
            self.query_point();
            self.query_range();
            if step % check_every == 0 {
                self.check_state();
            }
        }
        self.check_state();
        // Drain completely: the table must return to all zeros.
        while !self.live.is_empty() {
            self.remove_live();
            if self.live.len() % check_every.max(7) == 0 {
                self.check_state();
            }
        }
        self.check_state();
        let d = self.filter.dump();
        assert!(
            d.occupieds.is_empty() && d.runends.is_empty() && d.slots.is_empty(),
            "{}",
            self.label
        );
        assert_eq!(self.filter.slots_used(), 0);
    }
}

fn sweep(dists: &[Dist], auto_expand: bool, ops: usize, check_every: usize) {
    let params: &[(u32, u32)] = &[
        (1, 1),
        (1, 4),
        (2, 2),
        (3, 1),
        (3, 6),
        (4, 3),
        (5, 9),
        (8, 4),
        (8, 12),
        (13, 2),
        (10, 20),
        (30, 20),
        (40, 23), // 64-bit slots
        (62, 1),  // 64-bit slots, tiny fingerprint
    ];
    let mut seed = 1;
    for &(r, f) in params {
        for &qbits in &[6u32, 7, 9] {
            for &dist in dists {
                seed += 1;
                Harness::new(seed, r, f, qbits, dist, auto_expand).run(ops, check_every);
            }
        }
    }
}

#[test]
fn sparse_keys_fixed_size() {
    sweep(&[Dist::Sparse], false, 1500, 1);
}

#[test]
fn clustered_keys_fixed_size() {
    sweep(&[Dist::Clustered(3), Dist::Clustered(40)], false, 1500, 1);
}

#[test]
fn dense_keys_fixed_size() {
    sweep(&[Dist::Dense(40), Dist::Dense(3000)], false, 1500, 1);
}

#[test]
fn auto_expanding() {
    sweep(
        &[Dist::Sparse, Dist::Clustered(40), Dist::Dense(3000)],
        true,
        2500,
        3,
    );
}

#[test]
fn larger_tables() {
    for (i, &(r, f, dist)) in [
        (5u32, 10u32, Dist::Sparse),
        (8, 8, Dist::Clustered(2000)),
        (10, 6, Dist::Dense(1 << 16)),
        (4, 12, Dist::Dense(1 << 13)),
    ]
    .iter()
    .enumerate()
    {
        Harness::new(1000 + i as u64, r, f, 12, dist, false).run(30_000, 997);
        Harness::new(2000 + i as u64, r, f, 8, dist, true).run(30_000, 997);
    }
}

/// One keepsake box spanning more than 65535 slots: exercises block offsets
/// that do not fit the compact 16-bit array, very long runs, and in-place
/// edits deep inside a large tail.
#[test]
fn giant_box_and_big_offsets() {
    let (r, f, qbits) = (20, 1, 17);
    let mut h = Harness::new(77, r, f, qbits, Dist::Sparse, false);
    let prefix = 0xABCDEu64 << r;
    for m in 0..75_000u64 {
        h.insert(prefix | m);
    }
    assert!(h.filter.slots_used() > 66_000);
    h.check_state();
    for i in 0..600 {
        let m = h.rng.below(1 << r);
        h.insert(prefix | m);
        if i % 3 == 0 {
            h.remove_live();
        }
        h.query_point();
        h.query_range();
    }
    h.check_state();
    for _ in 0..3000 {
        let k = h.key();
        h.insert(k);
        h.query_range();
    }
    h.check_state();
    h.run(2000, 500);
}

/// Once the entries that blocked expansion are gone, `insert` grows the table again.
#[test]
fn auto_expansion_resumes_after_removals() {
    for seed in 0..20 {
        let mut h = Harness::new(9000 + seed, 8, 3, 6, Dist::Sparse, true);
        for _ in 0..2 {
            for _ in 0..1500 {
                let k = h.key();
                h.insert(k);
            }
            while !h.live.is_empty() {
                h.remove_live();
            }
            h.check_state();
        }
    }
}
