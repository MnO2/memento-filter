//! A tour of the API: build a filter, insert, query points and ranges, remove.
//!
//! ```text
//! cargo run --example basic
//! ```

use memento_filter::{Error, MementoFilter};

fn main() -> Result<(), Error> {
    // Room for about 10 000 keys before the table has to grow.
    //
    // `memento_bits = 8`: the low 8 bits of a key are stored verbatim and the
    // remaining high bits (the prefix) are hashed, so keys come in partitions
    // of 256 consecutive values and any range of up to 256 keys costs at most
    // two hash probes.
    //
    // `fingerprint_bits = 12`: each probe has a false positive probability of
    // about 2^-12.
    let mut filter = MementoFilter::builder()
        .capacity(10_000)
        .memento_bits(8)
        .fingerprint_bits(12)
        .build()?;

    // Order ids of one customer cluster around a few values.
    for id in [1_000_017, 1_000_020, 1_000_090, 7_340_001] {
        filter.insert(id)?;
    }

    // Point queries never miss a stored key.
    assert!(filter.may_contain(1_000_020));
    assert!(!filter.may_contain(1_000_021));

    // Range queries are inclusive on both ends.
    assert!(filter.may_contain_range(1_000_018, 1_000_025)); // holds 1_000_020
    assert!(!filter.may_contain_range(1_000_021, 1_000_089)); // between two keys
    assert!(!filter.may_contain_range(2_000_000, 2_000_100)); // nowhere near

    // Any Rust range syntax works too.
    assert!(filter.may_contain_in(1_000_000..1_000_018));
    assert!(!filter.may_contain_in(1_000_000..1_000_017));
    assert!(filter.may_contain_in(7_000_000..));

    // Keys can be removed again. Duplicates are counted: a key inserted twice
    // has to be removed twice.
    filter.insert(1_000_020)?;
    assert!(filter.remove(1_000_020));
    assert!(filter.may_contain(1_000_020));
    assert!(filter.remove(1_000_020));
    assert!(!filter.may_contain(1_000_020));

    println!(
        "{} keys in {} of {} slots ({} quotient + {} fingerprint + {} memento bits), {} bytes",
        filter.len(),
        filter.slots_used(),
        filter.capacity(),
        filter.quotient_bits(),
        filter.fingerprint_bits(),
        filter.memento_bits(),
        filter.memory_usage(),
    );
    Ok(())
}
