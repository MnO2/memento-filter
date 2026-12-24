//! Introspection for the test-suite and the Lean differential harness. Not
//! part of the public API.

use super::{MementoFilter, BIG_OFFSET};
use crate::bits::next_set_bit;

impl MementoFilter {
    /// Raw view of the table: occupied quotients, run-end positions and the
    /// slot values up to the last slot in use.
    #[doc(hidden)]
    pub fn dump(&self) -> Dump {
        let mut occupieds = Vec::new();
        let mut from = 0;
        while let Some(q) = next_set_bit::<2, 0>(&self.meta, from, self.nslots) {
            occupieds.push(q);
            from = q + 1;
        }
        let mut runends = Vec::new();
        let mut from = 0;
        while let Some(i) = next_set_bit::<2, 1>(&self.meta, from, self.xnslots) {
            runends.push(i);
            from = i + 1;
        }
        let mut n = self.xnslots;
        while n > 0 && self.slot(n - 1) == 0 && !runends.last().is_some_and(|&e| e >= n - 1) {
            n -= 1;
        }
        let slots = (0..n).map(|i| self.slot(i)).collect();
        Dump {
            quotient_bits: self.qbits,
            occupieds,
            runends,
            slots,
        }
    }

    /// Exhaustively checks the structural invariants of the table. Intended
    /// for tests; cost is linear in the table size.
    #[doc(hidden)]
    pub fn check_invariants(&self) -> Result<(), String> {
        let w = self.w as usize;
        let mut cursor = 0usize;
        let mut used = 0usize;
        let mut len = 0usize;
        let mut nruns = 0usize;
        let mut exhausted = 0usize;
        let mut ms = Vec::new();
        let mut enc = Vec::new();
        let mut expected_offsets = vec![0usize; self.nblocks];
        let mut next_block = 1usize;
        for (q, start, end) in self.runs() {
            nruns += 1;
            // Blocks starting at or before q see only earlier runs.
            while next_block < self.nblocks && (next_block << 6) <= q {
                expected_offsets[next_block] = cursor.saturating_sub(next_block << 6);
                next_block += 1;
            }
            if start != q.max(cursor) {
                return Err(format!(
                    "run {q}: starts at {start}, expected {}",
                    q.max(cursor)
                ));
            }
            if end > self.xnslots {
                return Err(format!("run {q}: ends past the table"));
            }
            for i in cursor..start {
                if self.slot(i) != 0 {
                    return Err(format!("free slot {i} is not zero"));
                }
            }
            if let Some(i) = next_set_bit::<2, 1>(&self.meta, cursor, end - 1) {
                return Err(format!(
                    "stray run-end bit at {i} (run {q} is {start}..{end})"
                ));
            }
            if self.run_bounds(q) != (start, end) {
                return Err(format!(
                    "run {q}: run_bounds {:?} != {:?}",
                    self.run_bounds(q),
                    (start, end)
                ));
            }
            let mut pos = start;
            let mut prev_phi = 0;
            while pos < end {
                let bx = self.parse_box(pos, end);
                if bx.phi == 0 || bx.phi > self.fieldmask {
                    return Err(format!("run {q}: bad field {:#x} at {pos}", bx.phi));
                }
                if bx.phi <= prev_phi {
                    return Err(format!("run {q}: fields not increasing at {pos}"));
                }
                prev_phi = bx.phi;
                exhausted += usize::from(bx.phi.trailing_zeros() >= self.cfg.f);
                if pos + bx.len > end {
                    return Err(format!("run {q}: box at {pos} overruns the run"));
                }
                ms.clear();
                enc.clear();
                self.decode_box(&bx, &mut ms);
                if ms.windows(2).any(|p| p[0] > p[1]) {
                    return Err(format!("run {q}: box at {pos} is not sorted: {ms:?}"));
                }
                self.encode_box(bx.phi, &ms, &mut enc);
                let got: Vec<u64> = (pos..pos + bx.len).map(|i| self.slot(i)).collect();
                if got != enc {
                    return Err(format!(
                        "run {q}: box at {pos} is not canonical: {got:x?} vs {enc:x?}"
                    ));
                }
                len += ms.len();
                pos += bx.len;
            }
            used += end - start;
            cursor = end;
        }
        while next_block < self.nblocks {
            expected_offsets[next_block] = cursor.saturating_sub(next_block << 6);
            next_block += 1;
        }
        for i in cursor..self.xnslots {
            if self.slot(i) != 0 {
                return Err(format!("free slot {i} is not zero"));
            }
        }
        if let Some(i) = next_set_bit::<2, 1>(&self.meta, cursor, self.xnslots) {
            return Err(format!("stray run-end bit at {i}"));
        }
        if let Some(i) = next_set_bit::<2, 0>(&self.meta, self.nslots, self.xnslots) {
            return Err(format!("occupied bit {i} outside the canonical range"));
        }
        let tail_bits = self.xnslots * w;
        if tail_bits & 63 != 0 && self.slots[tail_bits >> 6] >> (tail_bits & 63) != 0 {
            return Err("garbage after the last slot".into());
        }
        if self.slots[self.slots.len() - 1] != 0 && self.slots.len() - 1 > tail_bits >> 6 {
            return Err("garbage in the padding word".into());
        }
        if self.meta[2 * self.nblocks] != 0 || self.meta[2 * self.nblocks + 1] != 0 {
            return Err("garbage in the padding block".into());
        }
        for (b, &expected) in expected_offsets.iter().enumerate() {
            if self.offset(b) != expected {
                return Err(format!(
                    "block {b}: offset {} != {expected}",
                    self.offset(b)
                ));
            }
        }
        for (b, v) in &self.big_offsets {
            if self.offsets[*b] != BIG_OFFSET || *v < BIG_OFFSET as usize {
                return Err(format!("block {b}: stale big offset"));
            }
        }
        if used != self.used {
            return Err(format!(
                "used slots: counted {used}, recorded {}",
                self.used
            ));
        }
        if exhausted != self.exhausted {
            return Err(format!(
                "exhausted boxes: counted {exhausted}, recorded {}",
                self.exhausted
            ));
        }
        if len != self.len {
            return Err(format!("keys: counted {len}, recorded {}", self.len));
        }
        let noccupied: usize = (0..self.nblocks)
            .map(|b| self.meta[2 * b].count_ones() as usize)
            .sum();
        if noccupied != nruns {
            return Err(format!("occupied bits {noccupied} != runs {nruns}"));
        }
        Ok(())
    }
}

/// Raw table contents, see [`MementoFilter::dump`].
#[doc(hidden)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dump {
    /// Current number of quotient bits.
    pub quotient_bits: u32,
    /// Quotients that have a run, ascending.
    pub occupieds: Vec<usize>,
    /// Last slot of every run, ascending.
    pub runends: Vec<usize>,
    /// Slot values up to the last slot in use.
    pub slots: Vec<u64>,
}
