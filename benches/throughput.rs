//! Throughput, space and false positive rate of the filter.
//!
//! ```text
//! cargo bench --bench throughput                    # 2^16, 2^20 and 2^24 slots
//! cargo bench --bench throughput -- 20 26           # chosen table sizes (log2 slots)
//! cargo bench --bench throughput -- 20 dense        # one workload only
//! cargo bench --bench throughput -- --raw 20 sparse # one `name=value` line per run
//! ```
//!
//! `scripts/bench-reference.sh` runs this program with `--raw` next to
//! `benches/reference/driver.c`, which drives the authors' C implementation
//! through the same protocol on the same keys and queries. See
//! `docs/benchmarks.md` for the results and how to read them.
//!
//! # Protocol
//!
//! Keep in sync with `benches/reference/driver.c`.
//!
//! 1. **Fill.** Keys come from a SplitMix64 stream seeded with `q * 77 + r`.
//!    They are inserted into an empty table of `2^q` slots until 90% of the
//!    slots are in use (or, with `--keys <n>`, until `n` keys are in).
//!    `insert` is the average over the whole fill.
//! 2. **Queries.** A second stream seeded with `0xABCDEF + q` shuffles the
//!    keys; the first two million are the hit queries. As many miss queries
//!    are drawn from the upper half of the key space, which holds no key.
//!    Each kind of query is timed as the fastest of several passes over its
//!    inputs, after one warm-up pass.
//! 3. **Churn.** A quarter of the hit keys are removed from the full table
//!    (`remove`) and inserted again (`reinsert`).
//! 4. **Growth.** A copy of the table is doubled (`expand`, per stored key).
//!
//! # Workloads
//!
//! * `sparse`: uniformly random keys, `r = 5`, `f = 10`: one key per
//!   partition, so every keepsake box holds a single memento.
//! * `dense`: random keys inside `2^(q - 4)` scattered partitions of `2^10`
//!   keys, `r = 10`, `f = 10`. At 90% load every partition holds about 26
//!   keys, whatever the table size: long keepsake boxes.
//!
//! Range queries are half a partition long. `range_miss1` stays inside one
//! partition (one probe); `range_miss2` may straddle two (up to two probes).

use memento_filter::MementoFilter;
use std::hint::black_box;
use std::time::Instant;

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

struct Workload {
    name: &'static str,
    memento_bits: u32,
    fingerprint_bits: u32,
    /// Draws a key for a table of `2^q` slots.
    key: fn(&mut Rng, u32) -> u64,
}

const WORKLOADS: [Workload; 2] = [
    Workload {
        name: "sparse",
        memento_bits: 5,
        fingerprint_bits: 10,
        key: sparse_key,
    },
    Workload {
        name: "dense",
        memento_bits: 10,
        fingerprint_bits: 10,
        key: dense_key,
    },
];

/// Uniform over the lower half of the key space.
fn sparse_key(rng: &mut Rng, _q: u32) -> u64 {
    rng.next() >> 1
}

/// One of `2^(q - 4)` partitions scattered over the lower half of the key
/// space, and a random memento inside it.
fn dense_key(rng: &mut Rng, q: u32) -> u64 {
    let partition = rng.next() % (1 << (q - 4));
    (partition.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 12 << 10) | (rng.next() & 1023)
}

/// Calls `f` on every input; nanoseconds per call.
fn pass<T: Copy>(inputs: &[T], f: &mut impl FnMut(T)) -> f64 {
    let start = Instant::now();
    for &x in inputs {
        f(x);
    }
    start.elapsed().as_nanos() as f64 / inputs.len().max(1) as f64
}

/// For read-only operations: one warm-up pass, then enough passes to cover
/// four million calls (at most 200); the fastest pass counts.
fn best<T: Copy>(inputs: &[T], mut f: impl FnMut(T)) -> f64 {
    pass(inputs, &mut f);
    let passes = (4_000_000 / inputs.len().max(1)).clamp(1, 200);
    (0..passes)
        .map(|_| pass(inputs, &mut f))
        .fold(f64::INFINITY, f64::min)
}

/// What one run measured. Times are in nanoseconds per operation.
struct Report {
    keys: usize,
    slot_bits: u32,
    bytes: usize,
    load: f64,
    insert: f64,
    point_hit: f64,
    point_miss: f64,
    range_hit: f64,
    range_miss1: f64,
    range_miss2: f64,
    remove: f64,
    reinsert: f64,
    expand: f64,
    /// False positive rates, in percent.
    fpr_point: f64,
    fpr_range: f64,
}

fn run(q: u32, w: &Workload, fixed_keys: Option<usize>) -> Report {
    let (r, f) = (w.memento_bits, w.fingerprint_bits);
    let mut filter = MementoFilter::builder()
        .quotient_bits(q)
        .fingerprint_bits(f)
        .memento_bits(r)
        .auto_expand(false)
        .build()
        .unwrap();
    let target = (filter.capacity() as f64 * 0.90) as usize;

    // 1. Fill.
    let mut rng = Rng(q as u64 * 77 + r as u64);
    let mut keys: Vec<u64> = Vec::new();
    let mut chunk: Vec<u64> = Vec::new();
    let mut insert_ns = 0u128;
    'fill: loop {
        chunk.clear();
        let want = match fixed_keys {
            Some(n) => (n - keys.len()).min(1 << 16),
            None => 1 << 16,
        };
        if want == 0 {
            break;
        }
        chunk.extend((0..want).map(|_| (w.key)(&mut rng, q)));
        let start = Instant::now();
        for (done, &k) in chunk.iter().enumerate() {
            if fixed_keys.is_none() && filter.slots_used() >= target {
                insert_ns += start.elapsed().as_nanos();
                keys.extend_from_slice(&chunk[..done]);
                break 'fill;
            }
            filter.insert(k).expect("insert failed during the fill");
        }
        insert_ns += start.elapsed().as_nanos();
        keys.extend_from_slice(&chunk);
    }
    let n = keys.len();
    let insert = insert_ns as f64 / n as f64;

    // 2. Queries.
    let mut qrng = Rng(0xABCDEF + q as u64);
    let mut hits = keys.clone();
    for i in (1..hits.len()).rev() {
        hits.swap(i, (qrng.next() % (i as u64 + 1)) as usize);
    }
    let probes = n.min(2_000_000);
    hits.truncate(probes);
    let misses: Vec<u64> = (0..probes).map(|_| (1u64 << 63) | qrng.next()).collect();
    let span = 1u64 << (r - 1);

    let mut lost = 0usize;
    let point_hit = best(&hits, |k| lost += !filter.may_contain(k) as usize);
    let point_miss = best(&misses, |k| {
        black_box(filter.may_contain(k));
    });
    let range_hit = best(&hits, |k| {
        lost += !filter.may_contain_range(k.saturating_sub(span / 2), k.saturating_add(span / 2))
            as usize
    });
    let range_miss1 = best(&misses, |k| {
        black_box(filter.may_contain_range(k, k | (span - 1)));
    });
    let range_miss2 = best(&misses, |k| {
        black_box(filter.may_contain_range(k, k.saturating_add(span)));
    });
    assert_eq!(lost, 0, "false negative");
    let fp_point = misses.iter().filter(|&&k| filter.may_contain(k)).count();
    let fp_range = misses
        .iter()
        .filter(|&&k| filter.may_contain_range(k, k | (span - 1)))
        .count();
    let bytes = filter.memory_usage();
    let load = filter.slots_used() as f64 / filter.capacity() as f64;

    // 3. Churn at full load.
    let churn = &hits[..probes / 4];
    let mut removed = 0usize;
    let remove = pass(churn, &mut |k| removed += filter.remove(k) as usize);
    assert_eq!(removed, churn.len());
    let reinsert = pass(churn, &mut |k| filter.insert(k).unwrap());

    // 4. Growth.
    let mut grown = filter.clone();
    let start = Instant::now();
    grown.expand().unwrap();
    let expand = start.elapsed().as_nanos() as f64 / n as f64;

    Report {
        keys: n,
        slot_bits: f + 1 + r,
        bytes,
        load,
        insert,
        point_hit,
        point_miss,
        range_hit,
        range_miss1,
        range_miss2,
        remove,
        reinsert,
        expand,
        fpr_point: 100.0 * fp_point as f64 / probes as f64,
        fpr_range: 100.0 * fp_range as f64 / probes as f64,
    }
}

fn main() {
    let mut raw = false;
    let mut fixed_keys: Option<usize> = None;
    let mut sizes: Vec<u32> = Vec::new();
    let mut only: Option<String> = None;
    // `cargo bench` passes `--bench`; without it (as under `cargo test
    // --benches`) only a small smoke run is made.
    let mut benching = false;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--bench" => benching = true,
            "--raw" => raw = true,
            "--keys" => {
                let n = args.next().and_then(|n| n.parse().ok());
                fixed_keys = Some(n.expect("--keys needs a number"));
            }
            "sparse" | "dense" => only = Some(arg),
            _ => match arg.parse() {
                Ok(q) => sizes.push(q),
                Err(_) => {
                    eprintln!(
                        "usage: throughput [--raw] [--keys <n>] [sparse|dense] [log2 slots ...]"
                    );
                    std::process::exit(2);
                }
            },
        }
    }
    if sizes.is_empty() {
        sizes = if benching { vec![16, 20, 24] } else { vec![8] };
    }

    if !raw {
        println!(
            "{:<5} {:<8} {:>9} {:>9} {:>7} {:>7} {:>7} {:>7} {:>7} {:>7} {:>7} {:>7} {:>7} {:>9}",
            "slots",
            "workload",
            "keys",
            "bits/key",
            "insert",
            "hit",
            "miss",
            "r-hit",
            "r-miss1",
            "r-miss2",
            "remove",
            "reins.",
            "expand",
            "fpr(range)"
        );
    }
    for &q in &sizes {
        for w in WORKLOADS
            .iter()
            .filter(|w| only.as_deref().is_none_or(|o| o == w.name))
        {
            let m = run(q, w, fixed_keys);
            let bits_per_key = m.bytes as f64 * 8.0 / m.keys as f64;
            if raw {
                println!(
                    "impl=rust q={q} workload={} keys={} slot_bits={} bytes={} \
                     bits_per_key={bits_per_key:.2} load={:.3} insert={:.1} point_hit={:.1} \
                     point_miss={:.1} range_hit={:.1} range_miss1={:.1} range_miss2={:.1} \
                     remove={:.1} reinsert={:.1} expand={:.1} fpr_point={:.5} fpr_range={:.5}",
                    w.name,
                    m.keys,
                    m.slot_bits,
                    m.bytes,
                    m.load,
                    m.insert,
                    m.point_hit,
                    m.point_miss,
                    m.range_hit,
                    m.range_miss1,
                    m.range_miss2,
                    m.remove,
                    m.reinsert,
                    m.expand,
                    m.fpr_point,
                    m.fpr_range,
                );
            } else {
                println!(
                    "2^{:<3} {:<8} {:>9} {:>9.1} {:>7.1} {:>7.1} {:>7.1} {:>7.1} {:>7.1} {:>7.1} \
                     {:>7.1} {:>7.1} {:>7.1} {:>8.4}%",
                    q,
                    w.name,
                    m.keys,
                    bits_per_key,
                    m.insert,
                    m.point_hit,
                    m.point_miss,
                    m.range_hit,
                    m.range_miss1,
                    m.range_miss2,
                    m.remove,
                    m.reinsert,
                    m.expand,
                    m.fpr_range,
                );
            }
        }
    }
    if !raw {
        println!("times in ns per operation; see the top of benches/throughput.rs");
    }
}
