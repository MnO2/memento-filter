//! One side of the comparison against the authors' reference implementation.
//!
//! `scripts/bench-reference.sh` runs this program and `scripts/reference_bench.c`
//! with the same arguments. Both follow the same protocol on the same keys and
//! queries, and print one line of `name=value` pairs:
//!
//! ```text
//! cargo run --release --example compare -- <log2 slots> <sparse|dense> [keys]
//! ```
//!
//! Protocol (keep in sync with `reference_bench.c`):
//!
//! 1. Keys come from a SplitMix64 stream seeded with `q * 77 + r`. Without a
//!    `keys` argument, keys are inserted until 90% of the slots are in use and
//!    the number inserted is reported; with it, exactly that many are inserted.
//! 2. A second stream seeded with `0xABCDEF + q` shuffles the keys (the first
//!    two million become the hit queries) and draws as many miss queries from
//!    the upper half of the key space.
//! 3. Queries are timed as the fastest of several passes after a warm-up pass.
//! 4. A quarter of the hit keys are removed and then inserted again.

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

fn sparse_key(rng: &mut Rng) -> u64 {
    rng.next() >> 1
}

fn dense_key(rng: &mut Rng) -> u64 {
    let partition = rng.next() % (1 << 22);
    (partition.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 12 << 10) | (rng.next() & 1023)
}

fn pass<T: Copy>(inputs: &[T], f: &mut impl FnMut(T)) -> f64 {
    let start = Instant::now();
    for &x in inputs {
        f(x);
    }
    start.elapsed().as_nanos() as f64 / inputs.len().max(1) as f64
}

fn best<T: Copy>(inputs: &[T], mut f: impl FnMut(T)) -> f64 {
    pass(inputs, &mut f);
    let passes = (4_000_000 / inputs.len().max(1)).clamp(1, 200);
    (0..passes)
        .map(|_| pass(inputs, &mut f))
        .fold(f64::INFINITY, f64::min)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: compare <log2 slots> <sparse|dense> [keys]");
        std::process::exit(2);
    }
    let q: u32 = args[1].parse().expect("log2 slots");
    let workload = args[2].as_str();
    let fixed: Option<usize> = args.get(3).map(|s| s.parse().expect("keys"));
    let (r, f, key): (u32, u32, fn(&mut Rng) -> u64) = match workload {
        "sparse" => (5, 10, sparse_key),
        "dense" => (10, 10, dense_key),
        _ => panic!("workload must be sparse or dense"),
    };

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
        let want = match fixed {
            Some(n) => (n - keys.len()).min(1 << 16),
            None => 1 << 16,
        };
        if want == 0 {
            break;
        }
        chunk.extend((0..want).map(|_| key(&mut rng)));
        let start = Instant::now();
        for (done, &k) in chunk.iter().enumerate() {
            if fixed.is_none() && filter.slots_used() >= target {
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

    // 3. Timed queries.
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

    // 4. Churn at full load.
    let churn = &hits[..probes / 4];
    let mut removed = 0usize;
    let remove = pass(churn, &mut |k| removed += filter.remove(k) as usize);
    assert_eq!(removed, churn.len());
    let reinsert = pass(churn, &mut |k| filter.insert(k).unwrap());

    println!(
        "impl=rust q={q} workload={workload} keys={n} slot_bits={} bytes={bytes} bits_per_key={:.2} \
         load={load:.3} insert={insert:.1} point_hit={point_hit:.1} point_miss={point_miss:.1} \
         range_hit={range_hit:.1} range_miss1={range_miss1:.1} range_miss2={range_miss2:.1} \
         remove={remove:.1} reinsert={reinsert:.1} fpr_point={:.5} fpr_range={:.5}",
        f + 1 + r,
        bytes as f64 * 8.0 / n as f64,
        100.0 * fp_point as f64 / probes as f64,
        100.0 * fp_range as f64 / probes as f64,
    );
}
