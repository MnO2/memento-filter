//! Conformance of the Rust filter with the verified Lean model.
//!
//! The Lean development in `lean/` proves its guarantees about a model whose
//! state is the *canonical table* of the stored entries. This test replays
//! operation scripts on the real filter and requires its answers and its
//! physical table to be identical, line for line, to what the Lean executable
//! `memento-model` prints for the same script.
//!
//! * `golden_vectors_match_lean_model` checks scripts and Lean outputs
//!   committed under `tests/lean_vectors/`; it needs no Lean toolchain.
//! * `live_differential_against_lean_model` generates fresh scripts and runs
//!   the Lean executable; it is skipped (with a note) if the executable has
//!   not been built. Build it with `cd lean && lake build`. Environment:
//!   `MEMENTO_FUZZ_ROUNDS` (default 2) and `MEMENTO_FUZZ_SEED` choose how many
//!   scripts are generated and from which seed, `MEMENTO_LEAN_MODEL` points
//!   at the executable, and `MEMENTO_REQUIRE_LEAN` turns the skip into a
//!   failure (used by CI).
//! * `regenerate_golden_vectors` (ignored by default) rewrites the committed
//!   vectors.

mod common;

use common::Rng;
use memento_filter::{Error, MementoFilter};
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

#[derive(Clone, Copy, Debug)]
enum Dist {
    Sparse,
    Clustered(u64),
    Dense(u64),
}

#[derive(Clone, Copy, Debug)]
struct Config {
    r: u32,
    f: u32,
    q: u32,
    dist: Dist,
    ops: usize,
    /// How often an explicit expansion is attempted, in percent of operations.
    expand_pct: u64,
}

const CAP: u64 = 6;

const GOLDEN: &[Config] = &[
    Config {
        r: 4,
        f: 16,
        q: 6,
        dist: Dist::Dense(200),
        ops: 400,
        expand_pct: 1,
    },
    Config {
        r: 1,
        f: 1,
        q: 6,
        dist: Dist::Dense(24),
        ops: 400,
        expand_pct: 0,
    },
    Config {
        r: 1,
        f: 4,
        q: 6,
        dist: Dist::Clustered(30),
        ops: 400,
        expand_pct: 2,
    },
    Config {
        r: 2,
        f: 3,
        q: 6,
        dist: Dist::Clustered(12),
        ops: 400,
        expand_pct: 2,
    },
    Config {
        r: 3,
        f: 5,
        q: 7,
        dist: Dist::Sparse,
        ops: 400,
        expand_pct: 1,
    },
    Config {
        r: 3,
        f: 2,
        q: 6,
        dist: Dist::Dense(60),
        ops: 400,
        expand_pct: 3,
    },
    Config {
        r: 5,
        f: 9,
        q: 7,
        dist: Dist::Clustered(40),
        ops: 500,
        expand_pct: 1,
    },
    Config {
        r: 8,
        f: 4,
        q: 6,
        dist: Dist::Dense(600),
        ops: 400,
        expand_pct: 2,
    },
    Config {
        r: 8,
        f: 12,
        q: 7,
        dist: Dist::Sparse,
        ops: 400,
        expand_pct: 1,
    },
    Config {
        r: 13,
        f: 2,
        q: 6,
        dist: Dist::Clustered(6),
        ops: 400,
        expand_pct: 2,
    },
    Config {
        r: 10,
        f: 20,
        q: 6,
        dist: Dist::Dense(3000),
        ops: 400,
        expand_pct: 1,
    },
    Config {
        r: 30,
        f: 20,
        q: 6,
        dist: Dist::Clustered(9),
        ops: 300,
        expand_pct: 1,
    },
    Config {
        r: 40,
        f: 23,
        q: 6,
        dist: Dist::Clustered(5),
        ops: 300,
        expand_pct: 1,
    },
    Config {
        r: 62,
        f: 1,
        q: 6,
        dist: Dist::Clustered(3),
        ops: 300,
        expand_pct: 0,
    },
    Config {
        r: 6,
        f: 3,
        q: 6,
        dist: Dist::Sparse,
        ops: 500,
        expand_pct: 4,
    },
    Config {
        r: 4,
        f: 6,
        q: 8,
        dist: Dist::Dense(4000),
        ops: 600,
        expand_pct: 1,
    },
];

fn new_filter(r: u32, f: u32, q: u32, seed: u64, cap: u64) -> MementoFilter {
    MementoFilter::builder()
        .quotient_bits(q)
        .fingerprint_bits(f)
        .memento_bits(r)
        .seed(seed)
        .auto_expand(false)
        .max_range_probes(cap)
        .build()
        .unwrap()
}

fn table_line(filter: &MementoFilter) -> String {
    let d = filter.dump();
    let csv = |v: &[usize]| {
        v.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",")
    };
    let slots = d
        .slots
        .iter()
        .map(|x| format!("{x:x}"))
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "T q={} occ={} ends={} slots={}",
        d.quotient_bits,
        csv(&d.occupieds),
        csv(&d.runends),
        slots
    )
}

/// Generates a script, using the real filter only to skip operations that the
/// model does not describe (inserts and expansions that fail for lack of
/// physical space).
fn generate(seed: u64, cfg: Config) -> String {
    let mut rng = Rng(seed ^ 0xC0FFEE);
    let hash_seed = rng.next();
    let mut filter = new_filter(cfg.r, cfg.f, cfg.q, hash_seed, CAP);
    let mut script = format!("P {} {} {} {} {}\n", cfg.r, cfg.f, cfg.q, hash_seed, CAP);
    let mut live: Vec<u64> = Vec::new();
    let part = 1u64 << cfg.r.min(40);
    let base = match cfg.dist {
        Dist::Sparse => 0,
        _ => (rng.next() >> 2) & !((1u64 << cfg.r) - 1),
    };
    let key = |rng: &mut Rng| match cfg.dist {
        Dist::Sparse => rng.next(),
        Dist::Clustered(prefixes) => {
            (base + (rng.below(prefixes) << cfg.r)) | (rng.next() & ((1u64 << cfg.r) - 1))
        }
        Dist::Dense(universe) => base + rng.below(universe),
    };
    for step in 0..cfg.ops {
        let roll = rng.below(100);
        let draining = step * 5 / cfg.ops == 3;
        let insert_weight = if draining { 15 } else { 48 };
        if roll < cfg.expand_pct {
            let mut probe = filter.clone();
            if matches!(probe.expand(), Ok(()) | Err(Error::FingerprintExhausted)) {
                let _ = filter.expand();
                script.push_str("E\n");
            }
        } else if roll < insert_weight {
            let k = if !live.is_empty() && rng.chance(1, 10) {
                live[rng.below(live.len() as u64) as usize]
            } else {
                key(&mut rng)
            };
            if filter.insert(k).is_ok() {
                live.push(k);
                writeln!(script, "I {k}").unwrap();
            }
        } else if roll < 70 {
            if !live.is_empty() {
                let k = live.swap_remove(rng.below(live.len() as u64) as usize);
                filter.remove(k);
                writeln!(script, "D {k}").unwrap();
            }
        } else if roll < 74 {
            // A key that is probably absent; the model defines what happens
            // either way.
            let k = key(&mut rng);
            filter.remove(k);
            writeln!(script, "D {k}").unwrap();
        } else if roll < 87 {
            let k = match rng.below(3) {
                0 if !live.is_empty() => live[rng.below(live.len() as u64) as usize],
                1 => rng.next(),
                _ => key(&mut rng),
            };
            writeln!(script, "Q {k}").unwrap();
        } else {
            let anchor = match rng.below(3) {
                0 if !live.is_empty() => live[rng.below(live.len() as u64) as usize],
                1 => rng.next(),
                _ => key(&mut rng),
            };
            let lo = anchor.wrapping_add(rng.below(2 * part)).wrapping_sub(part);
            let len = match rng.below(8) {
                0 => 0,
                1..=3 => rng.below(part),
                4..=5 => rng.below(4 * part),
                6 => rng.below(16 * part),
                _ => rng.next() >> rng.below(40),
            };
            let hi = if rng.chance(1, 20) {
                lo.wrapping_sub(1)
            } else {
                lo.saturating_add(len)
            };
            writeln!(script, "R {lo} {hi}").unwrap();
        }
        if step % 20 == 19 {
            script.push_str("T\n");
        }
    }
    script.push_str("T\n");
    script
}

/// Runs a script on the real filter, printing what the Lean model prints.
fn replay(script: &str) -> String {
    let mut lines = script.lines();
    let header: Vec<&str> = lines.next().expect("empty script").split(' ').collect();
    assert_eq!(header[0], "P");
    let num = |s: &str| s.parse::<u64>().unwrap();
    let mut filter = new_filter(
        num(header[1]) as u32,
        num(header[2]) as u32,
        num(header[3]) as u32,
        num(header[4]),
        num(header[5]),
    );
    let mut out = String::new();
    for line in lines {
        let words: Vec<&str> = line.split(' ').collect();
        match words[..] {
            ["I", k] => filter
                .insert(num(k))
                .expect("scripts only contain inserts that fit"),
            ["D", k] => writeln!(out, "D {}", filter.remove(num(k)) as u8).unwrap(),
            ["E"] => match filter.expand() {
                Ok(()) => out.push_str("E 1\n"),
                Err(Error::FingerprintExhausted) => out.push_str("E 0\n"),
                Err(e) => panic!("unexpected expansion failure: {e}"),
            },
            ["Q", k] => writeln!(out, "Q {}", filter.may_contain(num(k)) as u8).unwrap(),
            ["R", lo, hi] => writeln!(
                out,
                "R {}",
                filter.may_contain_range(num(lo), num(hi)) as u8
            )
            .unwrap(),
            ["T"] => {
                filter.check_invariants().unwrap();
                out.push_str(&table_line(&filter));
                out.push('\n');
            }
            _ => panic!("bad script line: {line:?}"),
        }
    }
    out
}

fn vectors_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_vectors")
}

fn lean_model() -> Option<PathBuf> {
    let path = match std::env::var_os("MEMENTO_LEAN_MODEL") {
        Some(p) => PathBuf::from(p),
        None => Path::new(env!("CARGO_MANIFEST_DIR")).join("lean/.lake/build/bin/memento-model"),
    };
    path.is_file().then_some(path)
}

fn run_lean(model: &Path, script: &str) -> String {
    let mut child = Command::new(model)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("failed to start the Lean model");
    let mut stdin = child.stdin.take().unwrap();
    let input = script.to_owned();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let output = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    assert!(output.status.success(), "the Lean model failed");
    String::from_utf8(output.stdout).unwrap()
}

fn assert_same(name: &str, script: &str, rust: &str, lean: &str) {
    if rust == lean {
        return;
    }
    let mismatch = rust.lines().zip(lean.lines()).position(|(a, b)| a != b);
    let i = mismatch.unwrap_or_else(|| rust.lines().count().min(lean.lines().count()));
    panic!(
        "{name}: output line {i} differs\n  rust: {:?}\n  lean: {:?}\n  script header: {}",
        rust.lines().nth(i),
        lean.lines().nth(i),
        script.lines().next().unwrap_or("")
    );
}

#[test]
fn golden_vectors_match_lean_model() {
    let dir = vectors_dir();
    let mut checked = 0;
    let mut answers = 0;
    for i in 0..GOLDEN.len() {
        let script = std::fs::read_to_string(dir.join(format!("{i:02}.script")))
            .expect("missing golden script; run the ignored test `regenerate_golden_vectors`");
        let expected = std::fs::read_to_string(dir.join(format!("{i:02}.expected"))).unwrap();
        let got = replay(&script);
        assert_same(&format!("vector {i:02}"), &script, &got, &expected);
        answers += expected.lines().count();
        checked += 1;
    }
    assert_eq!(checked, GOLDEN.len());
    assert!(
        answers > 3000,
        "suspiciously few answers compared: {answers}"
    );
}

/// The committed scripts are exactly what the generator produces, so the
/// golden vectors cannot silently drift from the generator.
#[test]
fn golden_scripts_are_reproducible() {
    for (i, &cfg) in GOLDEN.iter().enumerate() {
        let script = std::fs::read_to_string(vectors_dir().join(format!("{i:02}.script"))).unwrap();
        assert_eq!(script, generate(i as u64, cfg), "vector {i:02} is stale");
    }
}

#[test]
fn live_differential_against_lean_model() {
    let Some(model) = lean_model() else {
        assert!(
            std::env::var_os("MEMENTO_REQUIRE_LEAN").is_none(),
            "MEMENTO_REQUIRE_LEAN is set but the Lean model has not been built"
        );
        eprintln!("skipping: Lean model not built (run `lake build` in lean/)");
        return;
    };
    let base: u64 = std::env::var("MEMENTO_FUZZ_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(7_000);
    let rounds: u64 = std::env::var("MEMENTO_FUZZ_ROUNDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2);
    let mut compared = 0;
    for round in 0..rounds {
        for (i, &cfg) in GOLDEN.iter().enumerate() {
            let seed = base + round * 1000 + i as u64;
            let script = generate(
                seed,
                Config {
                    ops: cfg.ops / 2,
                    ..cfg
                },
            );
            let rust = replay(&script);
            let lean = run_lean(&model, &script);
            assert_same(&format!("seed {seed} {cfg:?}"), &script, &rust, &lean);
            compared += rust.lines().count();
        }
    }
    eprintln!("compared {compared} answers and table dumps against the Lean model");
}

#[test]
#[ignore = "rewrites tests/lean_vectors; needs the Lean model built"]
fn regenerate_golden_vectors() {
    let model = lean_model().expect("build the Lean model first: cd lean && lake build");
    let dir = vectors_dir();
    std::fs::create_dir_all(&dir).unwrap();
    for (i, &cfg) in GOLDEN.iter().enumerate() {
        let script = generate(i as u64, cfg);
        let expected = run_lean(&model, &script);
        std::fs::write(dir.join(format!("{i:02}.script")), &script).unwrap();
        std::fs::write(dir.join(format!("{i:02}.expected")), &expected).unwrap();
    }
}
