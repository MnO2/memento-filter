//! Throughput and space benchmark. Run with:
//!
//! ```text
//! cargo run --release --example bench [-- <log2 slots>...]
//! ```
//!
//! For every table size it fills the filter to 90% load and reports the time
//! per operation, the space per key and the measured false positive rate, for
//! a sparse workload (one key per partition) and a dense one (many keys per
//! partition).

use memento_filter::MementoFilter;
use std::hint::black_box;
use std::time::Instant;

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

fn shuffle(v: &mut [u64], rng: &mut Rng) {
    for i in (1..v.len()).rev() {
        v.swap(i, (rng.next() % (i as u64 + 1)) as usize);
    }
}

/// Runs `f` over `inputs`, returns nanoseconds per call.
fn time<T: Copy>(inputs: &[T], mut f: impl FnMut(T)) -> f64 {
    let start = Instant::now();
    for &x in inputs {
        f(x);
    }
    start.elapsed().as_nanos() as f64 / inputs.len().max(1) as f64
}

/// Like `time` for read-only operations: one warm-up pass, then enough passes
/// to cover at least four million calls; reports the fastest pass.
fn time_query<T: Copy>(inputs: &[T], mut f: impl FnMut(T)) -> f64 {
    time(inputs, &mut f);
    let passes = (4_000_000 / inputs.len().max(1)).clamp(1, 200);
    (0..passes)
        .map(|_| time(inputs, &mut f))
        .fold(f64::INFINITY, f64::min)
}

struct Workload {
    name: &'static str,
    memento_bits: u32,
    fingerprint_bits: u32,
    /// Generates the keys to insert until the filter reaches the target load.
    key: fn(&mut Rng) -> u64,
}

fn sparse_key(rng: &mut Rng) -> u64 {
    // Uniform over the lower half of the key space: one key per partition.
    rng.next() >> 1
}

fn dense_key(rng: &mut Rng) -> u64 {
    // Random partitions (of 2^10 keys) in the lower half, each receiving many
    // keys: about 40 keys per touched partition at the sizes benchmarked.
    let partition = rng.next() % (1 << 22);
    (partition.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 12 << 10) | (rng.next() & 1023)
}

fn run(qbits: u32, w: &Workload) {
    let mut filter = MementoFilter::builder()
        .quotient_bits(qbits)
        .fingerprint_bits(w.fingerprint_bits)
        .memento_bits(w.memento_bits)
        .auto_expand(false)
        .build()
        .unwrap();
    let target = (filter.capacity() as f64 * 0.90) as usize;
    let mut rng = Rng(qbits as u64 * 77 + w.memento_bits as u64);

    // Insert until 90% of the slots are in use.
    let mut keys: Vec<u64> = Vec::with_capacity(target);
    let mut batch: Vec<u64> = Vec::new();
    let mut insert_ns = 0.0;
    while filter.slots_used() < target {
        batch.clear();
        let want = ((target - filter.slots_used()) / 2).max(1024).min(target);
        batch.extend((0..want).map(|_| (w.key)(&mut rng)));
        let before = keys.len();
        let start = Instant::now();
        for &k in &batch {
            if filter.slots_used() >= target {
                break;
            }
            if filter.insert(k).is_ok() {
                keys.push(k);
            }
        }
        insert_ns += start.elapsed().as_nanos() as f64;
        if keys.len() == before {
            break;
        }
    }
    let n = keys.len();
    insert_ns /= n as f64;
    let bits_per_key = filter.memory_usage() as f64 * 8.0 / n as f64;

    let probes = n.min(2_000_000);
    let mut hits: Vec<u64> = keys.clone();
    shuffle(&mut hits, &mut rng);
    hits.truncate(probes);
    // Misses live in the untouched upper half of the key space.
    let misses: Vec<u64> = (0..probes).map(|_| (1u64 << 63) | rng.next()).collect();
    let span = 1u64 << (w.memento_bits - 1);

    let mut missing = 0usize;
    let point_hit = time_query(&hits, |k| missing += !filter.may_contain(k) as usize);
    let point_miss = time_query(&misses, |k| {
        black_box(filter.may_contain(k));
    });
    let range_hit = time_query(&hits, |k| {
        missing += !filter.may_contain_range(k.saturating_sub(span / 2), k.saturating_add(span / 2))
            as usize
    });
    assert_eq!(missing, 0, "false negative");
    let range_miss = time_query(&misses, |k| {
        black_box(filter.may_contain_range(k, k | (span - 1)));
    });
    let range_miss2 = time_query(&misses, |k| {
        black_box(filter.may_contain_range(k, k.saturating_add(span)));
    });
    let fp_range = misses
        .iter()
        .filter(|&&k| filter.may_contain_range(k, k | (span - 1)))
        .count();

    // Remove and re-insert a slice of the keys at full load.
    let churn: Vec<u64> = hits.iter().copied().take(probes / 4).collect();
    let remove_ns = time(&churn, |k| {
        black_box(filter.remove(k));
    });
    let reinsert_ns = time(&churn, |k| {
        filter.insert(k).unwrap();
    });

    let mut grown = filter.clone();
    let start = Instant::now();
    grown.expand().unwrap();
    let expand_ns = start.elapsed().as_nanos() as f64 / n as f64;

    println!(
        "{:<7} 2^{:<2} keys={:>9}  bits/key={:>5.1}  insert={:>6.1}  hit={:>6.1}  miss={:>6.1}  \
         range-hit={:>6.1}  range-miss={:>6.1}/{:>6.1}  remove={:>6.1}  reinsert={:>6.1}  \
         expand={:>5.1}  fpr(range)={:.4}%",
        w.name,
        qbits,
        n,
        bits_per_key,
        insert_ns,
        point_hit,
        point_miss,
        range_hit,
        range_miss,
        range_miss2,
        remove_ns,
        reinsert_ns,
        expand_ns,
        100.0 * fp_range as f64 / misses.len() as f64,
    );
}

fn main() {
    let sizes: Vec<u32> = std::env::args()
        .skip(1)
        .filter_map(|a| a.parse().ok())
        .collect();
    let sizes = if sizes.is_empty() {
        vec![16, 20, 24]
    } else {
        sizes
    };
    let workloads = [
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
    println!("times in ns/op; range-miss is same-partition / two-partition");
    for &q in &sizes {
        for w in &workloads {
            run(q, w);
        }
    }
}
