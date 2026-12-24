//! Point and range queries.
//!
//! A query is cut into one probe per partition it touches. A probe hashes
//! the partition's prefix, walks the run of its quotient and, in every box
//! whose fingerprint matches, looks for a memento inside the probed interval.
//! The minimum and maximum of a box sit in its first two slots, so only a
//! probe strictly inside them has to search the tail.
//!
//! `physProbe_table` and `query_iff` in `Memento/Filter.lean` prove that
//! this procedure, run on the canonical table, answers `true` exactly when
//! some stored entry covers some key of the range.

use super::MementoFilter;
use crate::hash::mix64;
use std::ops::{Bound, RangeBounds};

impl MementoFilter {
    /// Whether the filter may contain `key`. Never returns `false` for a key
    /// that is present.
    #[inline]
    pub fn may_contain(&self, key: u64) -> bool {
        let m = key & self.mmask;
        self.probe(key >> self.cfg.r, m, m)
    }

    /// Whether the filter may contain a key in the inclusive range
    /// `[lo, hi]`. Never returns `false` if such a key is present; returns
    /// `false` when `lo > hi`.
    ///
    /// Ranges no longer than `2^memento_bits` take at most two probes. Longer
    /// ranges take one probe per partition they touch, up to
    /// [`Builder::max_range_probes`](crate::Builder::max_range_probes); beyond that the answer is `true`
    /// whenever the filter is non-empty.
    #[inline]
    pub fn may_contain_range(&self, lo: u64, hi: u64) -> bool {
        if lo > hi {
            return false;
        }
        let r = self.cfg.r;
        let mmask = self.mmask;
        let p_lo = lo >> r;
        let p_hi = hi >> r;
        if p_lo == p_hi {
            return self.probe(p_lo, lo & mmask, hi & mmask);
        }
        if p_hi - p_lo >= self.cfg.max_range_probes {
            return self.len != 0;
        }
        if self.probe(p_lo, lo & mmask, mmask) || self.probe(p_hi, 0, hi & mmask) {
            return true;
        }
        let mut p = p_lo + 1;
        while p < p_hi {
            if self.probe(p, 0, mmask) {
                return true;
            }
            p += 1;
        }
        false
    }

    /// [`may_contain_range`](Self::may_contain_range) for any range syntax,
    /// e.g. `filter.may_contain_in(10..20)`.
    pub fn may_contain_in<R: RangeBounds<u64>>(&self, range: R) -> bool {
        let lo = match range.start_bound() {
            Bound::Included(&x) => x,
            Bound::Excluded(&x) => match x.checked_add(1) {
                Some(v) => v,
                None => return false,
            },
            Bound::Unbounded => 0,
        };
        let hi = match range.end_bound() {
            Bound::Included(&x) => x,
            Bound::Excluded(&x) => match x.checked_sub(1) {
                Some(v) => v,
                None => return false,
            },
            Bound::Unbounded => u64::MAX,
        };
        self.may_contain_range(lo, hi)
    }

    /// Whether some box matching `prefix` holds a memento in `[lo, hi]`.
    #[inline]
    fn probe(&self, prefix: u64, lo: u64, hi: u64) -> bool {
        let h = mix64(prefix ^ self.cfg.seed);
        let q = (h & (self.nslots as u64 - 1)) as usize;
        if (self.meta[(q >> 6) * 2] >> (q & 63)) & 1 == 0 {
            return false;
        }
        // The run almost always starts in the cache line of slot `q`. The
        // processor reaches this point speculatively while the metadata is
        // still loading, so in a large table the two cache misses overlap.
        self.touch(q);
        let qf = (((h >> self.qbits) & self.fpmask) << 1) | 1;
        self.probe_run(q, qf, lo, hi)
    }

    /// [`probe`](Self::probe) for an occupied quotient `q`: walks the boxes of
    /// its run, parsing each just far enough to skip it or answer.
    fn probe_run(&self, q: usize, qf: u64, lo: u64, hi: u64) -> bool {
        let (start, end) = self.run_bounds(q);
        let r = self.cfg.r;
        let mmask = self.mmask;
        let mut pos = start;
        let mut s0 = self.slot(pos);
        loop {
            let phi = s0 >> r;
            let m0 = s0 & mmask;
            let matches = self.fp_matches(qf, phi);
            let next = pos + 1;
            if next >= end {
                return matches && lo <= m0 && m0 <= hi;
            }
            let s1 = self.slot(next);
            if s1 > mmask {
                // The next slot starts another box, so this one is a singleton.
                if matches && lo <= m0 && m0 <= hi {
                    return true;
                }
                pos = next;
                s0 = s1;
                continue;
            }
            if m0 < s1 {
                if matches && ((lo <= m0 && m0 <= hi) || (lo <= s1 && s1 <= hi)) {
                    return true;
                }
                pos += 2;
            } else {
                // m0 is the maximum, s1 the minimum.
                let tb = self.tail_bit(pos);
                let (count, nd) = self.read_count(tb);
                if matches && lo <= m0 && s1 <= hi {
                    if lo <= s1 || m0 <= hi {
                        return true;
                    }
                    // min < lo <= hi < max: consult the sorted tail.
                    let i = self.tail_lower_bound(tb, nd, count, lo);
                    if i < count && self.cell(tb, nd + i) <= hi {
                        return true;
                    }
                }
                pos += 2 + self.tail_slots(nd + count);
            }
            if pos >= end {
                return false;
            }
            s0 = self.slot(pos);
        }
    }
}
