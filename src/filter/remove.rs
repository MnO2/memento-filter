//! Deletion.
//!
//! A deletion removes the memento from one keepsake box and gives back the
//! slots the box no longer needs. Giving back a slot is the exact inverse of
//! taking one during insertion: everything displaced behind it moves one slot
//! back towards its canonical position, so the table ends up as if the key
//! had never been inserted.
//!
//! When several boxes match (entries of different ages can share a prefix of
//! their fingerprints), the memento is taken from the one with the longest
//! fingerprint. `Tracks.remove` in `Memento/Abstract.lean` proves that this
//! choice keeps every remaining key covered by an entry of its own; taking a
//! shorter one could leave a remaining key without one.

use super::{BoxInfo, Kind, MementoFilter};
use crate::bits::{move_bits, zero_bits};

impl MementoFilter {
    /// Removes one occurrence of `key` and returns whether an entry was
    /// removed.
    ///
    /// Only remove keys that are present: like every fingerprint-based
    /// filter, removing a key that was never inserted may instead remove a
    /// colliding entry and cause false negatives for the key it stood for.
    pub fn remove(&mut self, key: u64) -> bool {
        let m = key & self.mmask;
        let (q, qf) = self.locate(key >> self.r);
        if !self.is_occupied(q) {
            return false;
        }
        self.touch(q);
        let (start, end) = self.run_bounds(q);
        // Among matching boxes that hold `m`, take the one with the longest
        // fingerprint. This keeps every remaining key covered by an entry.
        let mut best: Option<BoxInfo> = None;
        let mut pos = start;
        while pos < end {
            let bx = self.parse_box(pos, end);
            if self.fp_matches(qf, bx.phi)
                && best.is_none_or(|b| bx.phi.trailing_zeros() < b.phi.trailing_zeros())
                && self.box_contains(&bx, m)
            {
                best = Some(bx);
            }
            pos += bx.len;
        }
        let Some(bx) = best else {
            return false;
        };
        self.box_remove(q, start, end, &bx, m);
        self.len -= 1;
        true
    }

    /// Removes memento `m`, which it must hold, from box `bx` of the run
    /// `[start, end)` of quotient `q`.
    fn box_remove(&mut self, q: usize, start: usize, end: usize, bx: &BoxInfo, m: u64) {
        match bx.kind {
            Kind::Single => {
                if bx.phi.trailing_zeros() >= self.f {
                    self.exhausted -= 1;
                }
                self.close_gap(q, start, end, bx.pos, 1);
            }
            Kind::Pair => {
                let keep = if m == bx.a { bx.b } else { bx.a };
                self.set_slot(bx.pos, (bx.phi << self.r) | keep);
                self.close_gap(q, start, end, bx.pos + 1, 1);
            }
            Kind::Multi if bx.count >= 2 => self.multi_remove(q, start, end, bx, m),
            Kind::Multi => {
                // Two or three mementos: what is left has another shape.
                let len = self.multi_shrink(bx, m);
                if len < bx.len {
                    self.close_gap(q, start, end, bx.pos + len, bx.len - len);
                }
            }
        }
    }

    /// Removes `m` from a `Multi` box of two or three mementos (`count <= 1`)
    /// and returns how many of its slots are still needed.
    fn multi_shrink(&mut self, bx: &BoxInfo, m: u64) -> usize {
        debug_assert!(self.box_contains(bx, m));
        if bx.count == 0 {
            // Two equal mementos; the first slot already holds the one left.
            return 1;
        }
        let mid = self.cell((bx.pos + 2) * self.w as usize, bx.nd);
        let (lo, hi) = if m == bx.b {
            (mid, bx.a)
        } else if m == bx.a {
            (bx.b, mid)
        } else {
            (bx.b, bx.a)
        };
        let head = bx.phi << self.r;
        if lo < hi {
            self.set_slot(bx.pos, head | lo);
            self.set_slot(bx.pos + 1, hi);
            return 2;
        }
        // Equal mementos: maximum, minimum, and a tail with the count 0.
        self.set_slot(bx.pos, head | hi);
        self.set_slot(bx.pos + 1, lo);
        self.set_slot(bx.pos + 2, 0);
        3
    }

    /// Removes `m` from a `Multi` box that stays `Multi` (`count >= 2`).
    fn multi_remove(&mut self, q: usize, start: usize, end: usize, bx: &BoxInfo, m: u64) {
        let r = self.r as usize;
        let w = self.w as usize;
        let big = self.mmask as usize;
        let (c, nd) = (bx.count, bx.nd);
        let tb = (bx.pos + 2) * w;
        // Which tail cell leaves, and what replaces a removed extreme. The
        // maximum first: in a box of equal mementos it is also the minimum,
        // and taking the last cell moves no other.
        let idx = if m == bx.a {
            let new_max = self.cell(tb, nd + c - 1);
            self.set_slot(bx.pos, (bx.phi << self.r) | new_max);
            c - 1
        } else if m == bx.b {
            let new_min = self.cell(tb, nd);
            self.set_slot(bx.pos + 1, new_min);
            0
        } else {
            let i = self.tail_lower_bound(tb, nd, c, m);
            debug_assert!(i < c && self.cell(tb, nd + i) == m);
            i
        };
        let at = tb + (nd + idx) * r;
        move_bits::<1, 0>(&mut self.slots, at + r, at, (c - 1 - idx) * r);
        self.set_cell(tb, nd + c - 1, 0);
        let new_c = c - 1;
        let new_nd = new_c / big + 1;
        if new_nd < nd {
            // The count loses its final (zero) digit.
            move_bits::<1, 0>(&mut self.slots, tb + nd * r, tb + (nd - 1) * r, new_c * r);
            self.set_cell(tb, nd - 1 + new_c, 0);
            self.set_cell(tb, nd - 2, (big - 1) as u64);
        } else {
            self.set_cell(tb, nd - 1, (new_c % big) as u64);
        }
        let old_tail = bx.len - 2;
        let new_tail = self.tail_slots(new_nd + new_c);
        if new_tail < old_tail {
            self.close_gap(q, start, end, bx.pos + 2 + new_tail, old_tail - new_tail);
        }
    }

    /// Removes the `t` slots at `[p, p + t)` from the run `[start, end)` of
    /// quotient `q`, pulling the rest of the cluster back towards its
    /// canonical position.
    fn close_gap(&mut self, q: usize, start: usize, end: usize, p: usize, t: usize) {
        debug_assert!(t >= 1 && start <= p && p + t <= end);
        for i in 0..t {
            self.remove_slot(q, start, end - i, p);
        }
    }

    /// Removes slot `p` from the run `[start, end)` of quotient `q`. This is
    /// the exact inverse of inserting one slot at `p`: everything up to the
    /// next slot that is free or starts a run at its canonical position moves
    /// left by one.
    fn remove_slot(&mut self, q: usize, start: usize, end: usize, p: usize) {
        let w = self.w as usize;
        // `stop`: first slot at or after `end` that is not displaced, i.e. no
        // run of a smaller quotient reaches it.
        let mut stop = end;
        while stop < self.xnslots {
            let t = self.pending(stop, false);
            if t == 0 {
                break;
            }
            stop += t;
        }
        let stop = stop.min(self.xnslots);
        let n = stop - 1 - p;
        move_bits::<1, 0>(&mut self.slots, (p + 1) * w, p * w, n * w);
        zero_bits::<1, 0>(&mut self.slots, (stop - 1) * w, w);
        move_bits::<2, 1>(&mut self.meta, p + 1, p, n);
        self.clear_runend(stop - 1);
        if p == end - 1 {
            // The run lost its last slot, and with it its run-end bit.
            if p > start {
                self.set_runend(p - 1);
            } else {
                self.clear_occupied(q);
            }
        }
        for b in (q >> 6) + 1..=((stop - 1) >> 6) {
            let o = self.offset(b) - 1;
            self.set_offset(b, o);
        }
        self.used -= 1;
    }
}
