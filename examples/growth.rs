//! Growing a filter: automatic expansion, what it costs in false positives,
//! and where it stops.
//!
//! ```text
//! cargo run --release --example growth
//! ```

use memento_filter::{Error, MementoFilter};

fn main() {
    let mut rng = SplitMix64(7);

    // Start with room for a thousand keys and insert a million. The table
    // doubles whenever it is 95% full. Entries that were already there give
    // one fingerprint bit to their new slot address, so their false positive
    // rate doubles; entries inserted afterwards get all 16 bits.
    //
    // Each line below is printed right after a doubling, when the table is
    // half empty: that is where the space per key is at its worst.
    let mut filter = MementoFilter::builder()
        .capacity(1_000)
        .fingerprint_bits(16)
        .memento_bits(8)
        .build()
        .unwrap();
    println!(
        "{:>9} {:>6} {:>9} {:>12}",
        "keys", "slots", "bits/key", "range FPR"
    );
    let mut slots = filter.quotient_bits();
    for i in 1..=1_000_000u32 {
        filter.insert(rng.next() >> 1).unwrap();
        let grown = filter.quotient_bits() != slots;
        if grown || i == 1_000_000 {
            slots = filter.quotient_bits();
            println!(
                "{:>9} {:>6} {:>9.1} {:>11.4}%",
                filter.len(),
                format!("2^{slots}"),
                filter.memory_usage() as f64 * 8.0 / filter.len() as f64,
                100.0 * false_positive_rate(&filter, &mut rng),
            );
        }
    }

    // The limit: an entry that has no fingerprint bit left cannot move again.
    // A filter therefore grows by at most 2^fingerprint_bits relative to its
    // oldest entry. With 3-bit fingerprints that is three doublings.
    let mut small = MementoFilter::builder()
        .quotient_bits(6)
        .fingerprint_bits(3)
        .memento_bits(8)
        .build()
        .unwrap();
    small.insert(1).unwrap();
    for _ in 0..3 {
        small.expand().unwrap();
    }
    assert_eq!(small.expand(), Err(Error::FingerprintExhausted));
    println!(
        "\nwith 3-bit fingerprints: grew from 2^6 to 2^{} slots, then: {}",
        small.quotient_bits(),
        small.expand().unwrap_err(),
    );
    // The filter is unchanged and keeps working until it is physically full.
    assert!(small.may_contain(1));
}

/// Fraction of short range queries over a region without keys that the
/// filter does not rule out.
fn false_positive_rate(filter: &MementoFilter, rng: &mut SplitMix64) -> f64 {
    const QUERIES: usize = 200_000;
    let positives = (0..QUERIES)
        .filter(|_| {
            // Keys live in the lower half of the key space.
            let lo = (1 << 63) | rng.next();
            filter.may_contain_range(lo, lo.saturating_add(100))
        })
        .count();
    positives as f64 / QUERIES as f64
}

struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}
