//! Behavioural tests of the public API.

mod common;

use common::Rng;
use memento_filter::{Error, MementoFilter};

#[test]
fn paper_example() {
    // 8-bit keys, high 4 bits as the prefix.
    let mut f = MementoFilter::builder()
        .memento_bits(4)
        .fingerprint_bits(16)
        .build()
        .unwrap();
    f.insert(0x3A).unwrap();
    f.insert(0x3C).unwrap();
    assert!(!f.may_contain_range(0x35, 0x39));
    assert!(f.may_contain_range(0x3B, 0x3D));
    assert!(f.may_contain(0x3A));
    assert!(!f.may_contain(0x3B));
    assert_eq!(f.len(), 2);
}

#[test]
fn range_syntax_and_edges() {
    let mut f = MementoFilter::new(100, 20, 6).unwrap();
    assert!(!f.may_contain_range(0, u64::MAX));
    assert!(f.is_empty());
    for k in [0u64, 100, u64::MAX] {
        f.insert(k).unwrap();
    }
    assert!(f.may_contain(0) && f.may_contain(u64::MAX));
    assert!(f.may_contain_range(0, 0));
    assert!(f.may_contain_range(u64::MAX, u64::MAX));
    assert!(f.may_contain_range(u64::MAX - 5, u64::MAX));
    assert!(f.may_contain_range(0, u64::MAX));
    assert!(!f.may_contain_range(7, 3));
    assert!(f.may_contain_in(100..101));
    assert!(f.may_contain_in(..=0));
    assert!(f.may_contain_in(90..));
    assert!(f.may_contain_in(..));
    assert!(!f.may_contain_in(100..100));
    assert!(!f.may_contain_in(0..0));
    assert!(!f.may_contain_in((
        std::ops::Bound::Excluded(u64::MAX),
        std::ops::Bound::Unbounded
    )));
    // An excluded start is not part of the range; 99 to 105 share a partition.
    let after = |lo, hi| (std::ops::Bound::Excluded(lo), std::ops::Bound::Included(hi));
    assert!(!f.may_contain_in(after(100, 105)));
    assert!(f.may_contain_in(after(99, 105)));
    assert!(!f.may_contain_range(1, 99));
    assert!(!f.may_contain_range(101, 5000));
}

#[test]
fn duplicates_are_counted() {
    let mut f = MementoFilter::new(100, 16, 5).unwrap();
    for _ in 0..3 {
        f.insert(1234).unwrap();
    }
    assert_eq!(f.len(), 3);
    assert!(f.remove(1234));
    assert!(f.remove(1234));
    assert!(f.may_contain(1234));
    assert!(f.remove(1234));
    assert!(!f.may_contain(1234));
    assert!(!f.remove(1234));
    assert!(f.is_empty());
    f.check_invariants().unwrap();
}

#[test]
fn invalid_parameters() {
    let b = MementoFilter::builder;
    assert!(matches!(
        b().memento_bits(0).build(),
        Err(Error::InvalidParameters(_))
    ));
    assert!(matches!(
        b().fingerprint_bits(0).build(),
        Err(Error::InvalidParameters(_))
    ));
    assert!(matches!(
        b().memento_bits(40).fingerprint_bits(24).build(),
        Err(Error::InvalidParameters(_))
    ));
    assert!(matches!(
        b().quotient_bits(5).build(),
        Err(Error::InvalidParameters(_))
    ));
    assert!(matches!(
        b().quotient_bits(60).fingerprint_bits(8).build(),
        Err(Error::InvalidParameters(_))
    ));
    assert!(matches!(
        b().max_load_factor(0.0).build(),
        Err(Error::InvalidParameters(_))
    ));
    assert!(matches!(
        b().max_load_factor(1.5).build(),
        Err(Error::InvalidParameters(_))
    ));
    // The caller has not set `quotient_bits`, so the message has to name what
    // the caller did set.
    let e = b().capacity(1 << 20).fingerprint_bits(50).memento_bits(4);
    assert!(e.build().unwrap_err().to_string().contains("capacity"));
    // Valid widths, but the table is larger than any address space.
    assert!(matches!(
        b().quotient_bits(55).fingerprint_bits(9).build(),
        Err(Error::InvalidParameters(_))
    ));
    assert!(b().memento_bits(40).fingerprint_bits(23).build().is_ok());
    assert!(Error::Full.to_string().contains("full"));
}

#[test]
fn full_without_expansion_leaves_filter_intact() {
    let mut f = MementoFilter::builder()
        .quotient_bits(6)
        .fingerprint_bits(8)
        .memento_bits(4)
        .auto_expand(false)
        .build()
        .unwrap();
    let mut rng = Rng(3);
    let mut keys = Vec::new();
    let full = loop {
        let k = rng.next();
        match f.insert(k) {
            Ok(()) => keys.push(k),
            Err(e) => break e,
        }
    };
    assert_eq!(full, Error::Full);
    assert!(keys.len() >= 64, "only {} keys fit", keys.len());
    assert_eq!(f.len(), keys.len());
    f.check_invariants().unwrap();
    let before = f.dump();
    for _ in 0..100 {
        assert_eq!(f.insert(rng.next()), Err(Error::Full));
    }
    assert_eq!(f.dump(), before);
    assert!(keys.iter().all(|&k| f.may_contain(k)));
    // Room reappears after a removal.
    assert!(f.remove(keys[0]));
    f.insert(keys[0]).unwrap();
}

#[test]
fn grows_by_expansion_without_false_negatives() {
    let mut f = MementoFilter::builder()
        .capacity(64)
        .fingerprint_bits(14)
        .memento_bits(7)
        .build()
        .unwrap();
    let q0 = f.quotient_bits();
    let mut rng = Rng(11);
    let keys: Vec<u64> = (0..200_000).map(|_| rng.next() >> 20).collect();
    for (i, &k) in keys.iter().enumerate() {
        f.insert(k).unwrap();
        if i % 20_000 == 0 {
            f.check_invariants().unwrap();
        }
    }
    assert!(f.quotient_bits() >= q0 + 11);
    assert!(f.load_factor() <= 0.96);
    f.check_invariants().unwrap();
    for &k in &keys {
        assert!(f.may_contain(k));
        assert!(f.may_contain_range(k.saturating_sub(3), k + 3));
    }
    // Old entries have short fingerprints now, new ones long: the false
    // positive rate stays far below what uniform halving would give.
    let trials = 200_000;
    let fp = (0..trials)
        .filter(|_| {
            let lo = (1u64 << 50) + (rng.next() >> 16);
            f.may_contain_range(lo, lo + 100)
        })
        .count();
    let rate = fp as f64 / trials as f64;
    assert!(rate < 0.02, "false positive rate {rate}");
    for &k in &keys {
        assert!(f.remove(k));
    }
    assert!(f.is_empty());
    assert_eq!(f.slots_used(), 0);
    f.check_invariants().unwrap();
}

#[test]
fn expansion_stops_when_fingerprints_run_out() {
    let mut f = MementoFilter::builder()
        .quotient_bits(6)
        .fingerprint_bits(2)
        .memento_bits(4)
        .auto_expand(false)
        .build()
        .unwrap();
    f.insert(99).unwrap();
    f.expand().unwrap();
    f.expand().unwrap();
    assert_eq!(f.expand(), Err(Error::FingerprintExhausted));
    assert_eq!(f.quotient_bits(), 8);
    assert!(f.may_contain(99));
    f.check_invariants().unwrap();
    // Once the old entry is gone the filter can grow again.
    assert!(f.remove(99));
    f.insert(100).unwrap();
    f.expand().unwrap();
    assert!(f.may_contain(100));

    // With auto-expansion the same limit surfaces as `Full`, never as a
    // false negative.
    let mut g = MementoFilter::builder()
        .quotient_bits(6)
        .fingerprint_bits(1)
        .memento_bits(4)
        .build()
        .unwrap();
    let mut rng = Rng(5);
    let mut keys = Vec::new();
    loop {
        let k = rng.next();
        match g.insert(k) {
            Ok(()) => keys.push(k),
            Err(Error::Full) => break,
            Err(e) => panic!("{e}"),
        }
    }
    assert!(keys.len() > 100);
    assert!(keys.iter().all(|&k| g.may_contain(k)));
    g.check_invariants().unwrap();
}

#[test]
fn expansion_stops_when_the_hash_runs_out_of_bits() {
    // 55 fingerprint bits leave room for 9 quotient bits.
    let mut f = MementoFilter::builder()
        .quotient_bits(6)
        .fingerprint_bits(55)
        .memento_bits(4)
        .build()
        .unwrap();
    let mut rng = Rng(8);
    let mut keys = Vec::new();
    let full = loop {
        let k = rng.next();
        match f.insert(k) {
            Ok(()) => keys.push(k),
            Err(e) => break e,
        }
    };
    assert_eq!(full, Error::Full);
    assert_eq!(f.quotient_bits(), 9);
    // The limit is the hash: every entry has fingerprint bits left.
    let before = f.dump();
    assert_eq!(f.expand(), Err(Error::QuotientLimit));
    assert_eq!(f.dump(), before);
    assert!(keys.iter().all(|&k| f.may_contain(k)));
    f.check_invariants().unwrap();
}

#[test]
fn max_load_factor_decides_when_the_table_grows() {
    for load in [0.25, 0.5, 1.0] {
        let mut f = MementoFilter::builder()
            .quotient_bits(6)
            .fingerprint_bits(16)
            .max_load_factor(load)
            .build()
            .unwrap();
        let mut rng = Rng(17);
        // Several doublings: a grown table has to keep the setting.
        while f.quotient_bits() < 10 {
            let (q, reached) = (f.quotient_bits(), f.load_factor() >= load);
            f.insert(rng.next()).unwrap();
            assert_eq!(
                f.quotient_bits(),
                q + u32::from(reached),
                "max_load_factor {load}, table of 2^{q} slots"
            );
        }
    }
}

#[test]
fn capacity_accounts_for_the_load_factor() {
    for (keys, load, qbits) in [
        (64, 1.0, 6),
        (65, 1.0, 7),
        (64, 0.95, 7),
        (1000, 0.95, 11),
        (1000, 0.25, 12),
    ] {
        let mut f = MementoFilter::builder()
            .capacity(keys)
            .max_load_factor(load)
            .fingerprint_bits(16)
            .build()
            .unwrap();
        assert_eq!(f.quotient_bits(), qbits, "{keys} keys at load {load}");
        // One key per partition takes one slot, so all of them fit.
        let mut rng = Rng(29);
        for _ in 0..keys {
            f.insert(rng.next()).unwrap();
        }
        assert_eq!(f.quotient_bits(), qbits, "grew before it held {keys} keys");
    }
}

#[test]
fn memory_usage_matches_the_documented_slot_size() {
    let (f_bits, r) = (10, 8);
    let f = MementoFilter::builder()
        .quotient_bits(16)
        .fingerprint_bits(f_bits)
        .memento_bits(r)
        .build()
        .unwrap();
    let per_slot = f.memory_usage() as f64 * 8.0 / f.capacity() as f64;
    let documented = f64::from(f_bits + r + 1) + 2.25;
    // The spare slots at the end add `10 / sqrt(2^16)`, about 4%.
    assert!(
        per_slot >= documented && per_slot <= documented * 1.05,
        "{per_slot} bits per slot, documented are {documented}"
    );
}

#[test]
fn false_positive_rate_matches_theory() {
    // Sparse keys: one key per partition, so a probe of a random partition
    // collides with probability about load * 2^-f.
    let (f_bits, r) = (9u32, 8u32);
    let mut f = MementoFilter::builder()
        .quotient_bits(16)
        .fingerprint_bits(f_bits)
        .memento_bits(r)
        .auto_expand(false)
        .build()
        .unwrap();
    let mut rng = Rng(42);
    let n = 58_000;
    for _ in 0..n {
        f.insert(rng.next() >> 1).unwrap();
    }
    let load = n as f64 / 65536.0;
    let trials = 400_000;
    // Whole-partition ranges in the untouched upper half of the key space.
    let fp = (0..trials)
        .filter(|_| {
            let p = (1u64 << 55) + (rng.next() >> 10);
            f.may_contain_range(p << r, (p << r) + 255)
        })
        .count();
    let rate = fp as f64 / trials as f64;
    let expected = load / (1u64 << f_bits) as f64;
    assert!(
        rate > expected * 0.7 && rate < expected * 1.3,
        "rate {rate}, expected about {expected}"
    );
    // Point queries additionally need the memento to match.
    let fp = (0..trials)
        .filter(|_| f.may_contain((1u64 << 63) | rng.next()))
        .count();
    let point = fp as f64 / trials as f64;
    assert!(point < expected / 20.0, "point rate {point}");
}

#[test]
fn filter_is_send_and_sync() {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<MementoFilter>();
    assert_send_sync::<Error>();
}

#[test]
fn clone_is_independent() {
    let mut a = MementoFilter::new(100, 12, 6).unwrap();
    a.insert(5).unwrap();
    let mut b = a.clone();
    b.insert(1 << 30).unwrap();
    assert!(b.remove(5));
    assert!(a.may_contain(5) && !a.may_contain(1 << 30));
    assert!(!b.may_contain(5) && b.may_contain(1 << 30));
    assert!(format!("{a:?}").contains("MementoFilter"));
    assert!(a.memory_usage() > 0 && a.capacity() >= 100);
    assert_eq!((a.fingerprint_bits(), a.memento_bits()), (12, 6));
}
