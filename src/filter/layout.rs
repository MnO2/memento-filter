//! Where runs are: rank/select navigation over the occupied and run-end
//! bitmaps, and the search for free slots.
//!
//! `Memento/Layout.lean` proves the underlying fact: in a table laid out as
//! described in the [parent module](super), the run of an occupied quotient
//! `q` ends at the `rank(occupied, q)`-th set bit of the run-end bitmap, and
//! starts at `q` or right after the previous run, whichever is later. The
//! block offsets used here only shorten the search for that bit.

use super::MementoFilter;
use crate::bits::{get_bits, next_set_bit, select64};

impl MementoFilter {
    /// Returns `max(64 * block(x), E)` where `E` is the exclusive end of the
    /// last run whose quotient is `<= x` (0 if there is none). In particular
    /// the result is `> x` iff slot `x` is used by such a run, and for an
    /// occupied quotient `x` it is the exclusive end of its run.
    #[inline]
    pub(super) fn runs_end(&self, x: usize) -> usize {
        let b = x >> 6;
        let i = (x & 63) as u32;
        let base = (b << 6) + self.offset(b);
        let rank = (self.meta[b * 2] & (u64::MAX >> (63 - i))).count_ones();
        if rank == 0 {
            return base;
        }
        self.select_runend(base, rank - 1) + 1
    }

    /// Position of the `k`-th (0-based) run-end bit at or after `base`.
    #[inline]
    fn select_runend(&self, base: usize, mut k: u32) -> usize {
        let mut wi = base >> 6;
        let mut word = self.meta[wi * 2 + 1] & (u64::MAX << (base & 63));
        loop {
            let c = word.count_ones();
            if k < c {
                return (wi << 6) + select64(word, k) as usize;
            }
            k -= c;
            wi += 1;
            word = self.meta[wi * 2 + 1];
        }
    }

    /// `[start, end)` of the run of an occupied quotient.
    #[inline]
    pub(super) fn run_bounds(&self, q: usize) -> (usize, usize) {
        let end = self.runs_end(q);
        debug_assert!(end > q);
        // The run starts right after the last run-end bit in `[q, end - 1)`,
        // or at `q` if there is none.
        let span = end - 1 - q;
        if span > 64 {
            return (
                if q == 0 {
                    0
                } else {
                    q.max(self.runs_end(q - 1))
                },
                end,
            );
        }
        let keep = if span == 64 {
            u64::MAX
        } else {
            (1u64 << span) - 1
        };
        let bits = get_bits::<2, 1>(&self.meta, q, 64) & keep;
        (q + (64 - bits.leading_zeros() as usize), end)
    }

    /// A lower bound on the number of slots, starting at `x`, that are used
    /// by runs whose quotient is `<= x` (`inclusive`) or `< x` (otherwise).
    /// It is zero exactly when there is no such slot, i.e. when no such run
    /// reaches slot `x`.
    ///
    /// Unlike [`runs_end`](Self::runs_end) this needs no `select`: every run
    /// that has started but not ended before `x` owns at least one slot from
    /// `x` on, and those runs are counted with two popcounts. (This is the
    /// offset lower bound of the counting quotient filter.)
    #[inline]
    pub(super) fn pending(&self, x: usize, inclusive: bool) -> usize {
        let b = x >> 6;
        let i = x & 63;
        let off = self.offset(b);
        let upto = if inclusive {
            u64::MAX >> (63 - i)
        } else {
            (1u64 << i) - 1
        };
        let started = (self.meta[b * 2] & upto).count_ones() as usize;
        if off > i {
            // Still inside the slots spilled over from earlier blocks.
            return off - i + started;
        }
        let ended = ((self.meta[b * 2 + 1] & ((1u64 << i) - 1)) >> off).count_ones() as usize;
        started - ended
    }

    /// First unused slot at or after `x`.
    pub(super) fn find_first_empty(&self, mut x: usize) -> Option<usize> {
        while x < self.xnslots {
            let t = self.pending(x, true);
            if t == 0 {
                return Some(x);
            }
            x += t;
        }
        None
    }

    /// Recomputes every block offset from the occupied and run-end bitmaps.
    pub(super) fn rebuild_offsets(&mut self) {
        self.big_offsets.clear();
        self.offsets[0] = 0;
        for b in 1..self.nblocks {
            let e = self.runs_end((b << 6) - 1);
            self.offsets[b] = 0;
            self.set_offset(b, e.saturating_sub(b << 6));
        }
    }

    /// Iterates over `(quotient, start, end)` of every run, in table order,
    /// by scanning the two bitmaps (without using the block offsets).
    pub(super) fn runs(&self) -> Runs<'_> {
        Runs {
            filter: self,
            next_q: 0,
            cursor: 0,
        }
    }
}

/// Iterator returned by [`MementoFilter::runs`].
pub(super) struct Runs<'a> {
    filter: &'a MementoFilter,
    next_q: usize,
    cursor: usize,
}

impl Iterator for Runs<'_> {
    type Item = (usize, usize, usize);

    fn next(&mut self) -> Option<Self::Item> {
        let f = self.filter;
        let q = next_set_bit::<2, 0>(&f.meta, self.next_q, f.nslots)?;
        let start = q.max(self.cursor);
        let end = next_set_bit::<2, 1>(&f.meta, start, f.xnslots)? + 1;
        self.next_q = q + 1;
        self.cursor = end;
        Some((q, start, end))
    }
}
