//! What a range filter is for: skipping sorted runs that hold nothing in the
//! scanned range.
//!
//! A log-structured store keeps its data in several sorted runs. A range scan
//! has to look into every run, and each look costs a disk read, even though
//! most runs hold no key in a short range. With one filter per run the scan
//! only reads the runs whose filter says "maybe".
//!
//! ```text
//! cargo run --release --example range_scan
//! ```

use memento_filter::MementoFilter;

const RUNS: usize = 8;
const KEYS_PER_RUN: usize = 200_000;
const SCANS: usize = 200_000;
/// Scans cover up to this many consecutive keys.
const MAX_SCAN: u64 = 256;

/// A sorted run and its filter.
struct Run {
    keys: Vec<u64>,
    filter: MementoFilter,
}

impl Run {
    /// The disk read the filter is there to avoid: does the run hold a key
    /// in `[lo, hi]`?
    fn read(&self, lo: u64, hi: u64) -> bool {
        let i = self.keys.partition_point(|&k| k < lo);
        i < self.keys.len() && self.keys[i] <= hi
    }
}

fn main() {
    let mut rng = SplitMix64(42);

    let runs: Vec<Run> = (0..RUNS)
        .map(|_| {
            let mut keys: Vec<u64> = (0..KEYS_PER_RUN).map(|_| rng.next() >> 16).collect();
            keys.sort_unstable();
            // 2^8 = 256 keys per partition, so that a scan of up to 256 keys
            // touches at most two partitions.
            let mut filter = MementoFilter::new(KEYS_PER_RUN, 12, 8).unwrap();
            for &k in &keys {
                filter.insert(k).unwrap();
            }
            Run { keys, filter }
        })
        .collect();

    let (mut needed, mut read, mut wasted) = (0usize, 0usize, 0usize);
    for scan in 0..SCANS {
        // Half of the scans start right before a stored key, the others
        // anywhere (and are then almost always empty in every run).
        let lo = if scan % 2 == 0 {
            let run = &runs[rng.next() as usize % RUNS];
            run.keys[rng.next() as usize % KEYS_PER_RUN].saturating_sub(rng.next() % MAX_SCAN)
        } else {
            rng.next() >> 16
        };
        let hi = lo + rng.next() % MAX_SCAN;

        for run in &runs {
            let present = run.read(lo, hi);
            let maybe = run.filter.may_contain_range(lo, hi);
            assert!(maybe || !present, "a filter must never miss a key");
            needed += present as usize;
            read += maybe as usize;
            wasted += (maybe && !present) as usize;
        }
    }

    let lookups = SCANS * RUNS;
    let filter_bytes: usize = runs.iter().map(|r| r.filter.memory_usage()).sum();
    println!("{SCANS} scans over {RUNS} runs of {KEYS_PER_RUN} keys");
    println!("  without filters: {lookups} run reads");
    println!(
        "  with filters:    {read} run reads ({needed} needed, {wasted} wasted), {:.1}% of the reads avoided",
        100.0 * (lookups - read) as f64 / lookups as f64
    );
    println!(
        "  false positives: {:.4}% of the empty lookups",
        100.0 * wasted as f64 / (lookups - needed) as f64
    );
    println!(
        "  filter memory:   {:.1} bits per key",
        filter_bytes as f64 * 8.0 / (RUNS * KEYS_PER_RUN) as f64
    );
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
