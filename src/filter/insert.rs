//! Insertion.
//!
//! An insertion finds the keepsake box of the key's quotient and fingerprint
//! field, or the place in the run where a new box keeps the fields ordered,
//! and adds the memento there. A box that grows, or a new box, needs one or
//! more extra slots: `open_gap` shifts everything between that point and the
//! next free slots to the right, as in any quotient filter, and keeps the
//! run-end bits and block offsets in step.
//!
//! Adding to a long box only moves the tail cells behind the new memento; the
//! box is not decoded and re-encoded.

use super::{BoxInfo, Kind, MementoFilter};
use crate::bits::{move_bits, zero_bits};
use crate::error::Error;

impl MementoFilter {
    /// Inserts `key`. Duplicates are counted, so a key inserted twice must be
    /// removed twice.
    ///
    /// When the load factor is reached the table is first doubled, unless
    /// the filter was built with
    /// [`auto_expand(false)`](crate::Builder::auto_expand) or cannot
    /// [`expand`](Self::expand). That makes this insertion take time linear
    /// in the size of the table.
    ///
    /// # Errors
    ///
    /// [`Error::Full`] if there is no room for the key and the filter cannot
    /// expand; the filter is unchanged in that case.
    pub fn insert(&mut self, key: u64) -> Result<(), Error> {
        if self.cfg.auto_expand && self.used >= self.expand_at && self.can_expand() {
            // Best effort: a table that cannot grow, because there is no
            // memory for a larger one, may still have room.
            let _ = self.expand();
        }
        let prefix = key >> self.cfg.r;
        let m = key & self.mmask;
        let (q, phi) = self.locate(prefix);
        self.touch(q);
        match self.insert_entry(q, phi, m) {
            Err(Error::Full) if self.cfg.auto_expand && self.can_expand() => {
                self.expand().map_err(|_| Error::Full)?;
                let (q, phi) = self.locate(prefix);
                self.insert_entry(q, phi, m)
            }
            other => other,
        }
    }

    /// Inserts memento `m` with fresh field `phi` at quotient `q`. On failure
    /// nothing changes.
    fn insert_entry(&mut self, q: usize, phi: u64, m: u64) -> Result<(), Error> {
        let r = self.cfg.r;
        if !self.is_occupied(q) {
            // New run, placed after every run of a smaller quotient.
            let pos = q.max(self.runs_end(q));
            self.open_gap(q, pos, 1)?;
            self.set_slot(pos, (phi << r) | m);
            self.set_runend(pos);
            self.set_occupied(q);
            self.len += 1;
            return Ok(());
        }
        let (start, end) = self.run_bounds(q);
        let mut pos = start;
        while pos < end {
            let bx = self.parse_box(pos, end);
            if bx.phi == phi {
                self.box_add(q, end, &bx, m)?;
                self.len += 1;
                return Ok(());
            }
            if bx.phi > phi {
                break;
            }
            pos += bx.len;
        }
        // New singleton box at `pos`, keeping the run ordered by field.
        self.grow_run(q, end, pos, 1)?;
        self.set_slot(pos, (phi << r) | m);
        self.len += 1;
        Ok(())
    }

    /// Adds memento `m` to an existing box of quotient `q`, whose run ends
    /// (exclusively) at `run_end`.
    fn box_add(&mut self, q: usize, run_end: usize, bx: &BoxInfo, m: u64) -> Result<(), Error> {
        match bx.kind {
            Kind::Single if m != bx.a => {
                let (lo, hi) = if m < bx.a { (m, bx.a) } else { (bx.a, m) };
                self.grow_run(q, run_end, bx.pos + 1, 1)?;
                self.set_slot(bx.pos, (bx.phi << self.cfg.r) | lo);
                self.set_slot(bx.pos + 1, hi);
                Ok(())
            }
            Kind::Multi => self.multi_add(q, run_end, bx, m),
            _ => self.box_to_multi(q, run_end, bx, m),
        }
    }

    /// Adds `m` to a box that becomes `Multi` by it: a `Pair`, or a `Single`
    /// that already holds `m`.
    fn box_to_multi(
        &mut self,
        q: usize,
        run_end: usize,
        bx: &BoxInfo,
        m: u64,
    ) -> Result<(), Error> {
        let w = self.w as usize;
        let (min, mid, max) = match bx.kind {
            Kind::Single => (m, None, m),
            _ if m < bx.a => (m, Some(bx.a), bx.b),
            _ if m > bx.b => (bx.a, Some(bx.b), m),
            _ => (bx.a, Some(m), bx.b),
        };
        let count = usize::from(mid.is_some());
        let nd = self.count_digits(count);
        let t = 2 + self.tail_slots(nd + count) - bx.len;
        let at = bx.pos + bx.len;
        self.grow_run(q, run_end, at, t)?;
        zero_bits::<1, 0>(&mut self.slots, at * w, t * w);
        self.set_slot(bx.pos, (bx.phi << self.cfg.r) | max);
        self.set_slot(bx.pos + 1, min);
        // Without a middle memento the tail is just the count 0.
        if let Some(mid) = mid {
            let tb = self.tail_bit(bx.pos);
            // For `r = 1` this is not the last digit; a zero follows it.
            self.set_cell(tb, 0, 1);
            self.set_cell(tb, nd, mid);
        }
        Ok(())
    }

    /// Adds `m` to a `Multi` box in place, shifting only the cells behind it.
    fn multi_add(&mut self, q: usize, run_end: usize, bx: &BoxInfo, m: u64) -> Result<(), Error> {
        let r = self.cfg.r as usize;
        let w = self.w as usize;
        let big = self.mmask as usize;
        let (c, nd) = (bx.count, bx.nd);
        let new_c = c + 1;
        let new_nd = self.count_digits(new_c);
        let old_tail = bx.len - 2;
        let new_tail = self.tail_slots(new_nd + new_c);
        let delta = new_tail - old_tail;
        if delta > 0 {
            let at = bx.pos + bx.len;
            self.grow_run(q, run_end, at, delta)?;
            zero_bits::<1, 0>(&mut self.slots, at * w, delta * w);
        }
        let tb = self.tail_bit(bx.pos);
        // Which value enters the tail, and where.
        let (v, idx) = if m < bx.b {
            self.set_slot(bx.pos + 1, m);
            (bx.b, 0)
        } else if m >= bx.a {
            // Another copy of the maximum goes behind the ones in the tail,
            // where no cell has to move for it.
            self.set_slot(bx.pos, (bx.phi << self.cfg.r) | m);
            (bx.a, c)
        } else {
            (m, self.tail_lower_bound(tb, nd, c, m))
        };
        // Update the count; it gains a digit whenever it reaches a multiple of `big`.
        if new_nd > nd {
            move_bits::<1, 0>(&mut self.slots, tb + nd * r, tb + (nd + 1) * r, c * r);
            self.set_cell(tb, nd - 1, big as u64);
            self.set_cell(tb, nd, 0);
        } else {
            self.set_cell(tb, nd - 1, (new_c % big) as u64);
        }
        let at = tb + (new_nd + idx) * r;
        move_bits::<1, 0>(&mut self.slots, at, at + r, (c - idx) * r);
        self.set_cell(tb, new_nd + idx, v);
        Ok(())
    }

    /// Makes room for `t` slots at `pos`, in or directly after the run of
    /// quotient `q` that ends (exclusively) at `run_end`, and makes them part
    /// of that run. On failure nothing changes.
    #[inline]
    fn grow_run(&mut self, q: usize, run_end: usize, pos: usize, t: usize) -> Result<(), Error> {
        self.open_gap(q, pos, t)?;
        if pos == run_end {
            // The gap is behind the last slot, so the run-end bit has not
            // moved with the slots.
            self.clear_runend(run_end - 1);
            self.set_runend(run_end + t - 1);
        }
        Ok(())
    }

    /// Makes room for `t` slots at `pos`, which must lie in (or directly
    /// after) the run of quotient `q`, or be the position of a new run for an
    /// unoccupied `q`. Everything from `pos` up to the `t`-th following empty
    /// slot moves right. Run-end bits inside the gap are cleared; block
    /// offsets and the used-slot count are updated. On failure nothing changes.
    ///
    /// `t` is 1 or 2; no insertion needs more. A second copy of a `Single`
    /// memento adds a minimum and a one-cell tail, and what a tail gains at a
    /// time, a memento and its count digits, fits in two slots.
    fn open_gap(&mut self, q: usize, pos: usize, t: usize) -> Result<(), Error> {
        debug_assert!(t == 1 || t == 2);
        let first = self.find_first_empty(pos).ok_or(Error::Full)?;
        if t == 2 {
            // The slots between the two empty ones only move by one, and have
            // to get out of the way first.
            let second = self.find_first_empty(first + 1).ok_or(Error::Full)?;
            self.shift_right(first + 1, second, 1);
            self.extend_spill(q, second);
        }
        self.shift_right(pos, first, t);
        self.extend_spill(q, first);
        self.used += t;
        Ok(())
    }

    /// Moves the slots `[from, to)` and their run-end bits right by `by`, and
    /// clears the run-end bits of the slots this frees.
    #[inline]
    fn shift_right(&mut self, from: usize, to: usize, by: usize) {
        if from == to {
            // Nothing in the way: the wanted slot is free.
            return;
        }
        let w = self.w as usize;
        let n = to - from;
        move_bits::<1, 0>(&mut self.slots, from * w, (from + by) * w, n * w);
        move_bits::<2, 1>(&mut self.meta, from, from + by, n);
        zero_bits::<2, 1>(&mut self.meta, from, by);
    }

    /// Updates the block offsets after runs of quotient `q` and later have
    /// taken the empty slot `e`: every block in between starts with one more
    /// slot of an earlier block's run.
    #[inline]
    fn extend_spill(&mut self, q: usize, e: usize) {
        for b in (q >> 6) + 1..=(e >> 6) {
            self.inc_offset(b);
        }
    }
}
