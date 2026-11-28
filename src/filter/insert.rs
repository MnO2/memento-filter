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
    /// [`auto_expand(false)`](crate::Builder::auto_expand) or can no longer
    /// [`expand`](Self::expand). That makes this insertion take time linear
    /// in the size of the table.
    ///
    /// # Errors
    ///
    /// [`Error::Full`] if there is no room for the key and the filter cannot
    /// expand; the filter is unchanged in that case.
    pub fn insert(&mut self, key: u64) -> Result<(), Error> {
        if self.auto_expand && self.used >= self.expand_at && !self.expand_blocked {
            // Best effort: reaching an expansion limit is not an insertion failure.
            if self.expand().is_err() {
                self.expand_blocked = true;
            }
        }
        let prefix = key >> self.r;
        let m = key & self.mmask;
        let (q, phi) = self.locate(prefix);
        self.touch(q);
        match self.insert_entry(q, phi, m) {
            Err(Error::Full) if self.auto_expand && !self.expand_blocked => {
                if self.expand().is_err() {
                    self.expand_blocked = true;
                    return Err(Error::Full);
                }
                let (q, phi) = self.locate(prefix);
                self.insert_entry(q, phi, m)
            }
            other => other,
        }
    }

    /// Inserts memento `m` with fresh field `phi` at quotient `q`. On failure
    /// nothing changes.
    fn insert_entry(&mut self, q: usize, phi: u64, m: u64) -> Result<(), Error> {
        let r = self.r;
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
        self.open_gap(q, pos, 1)?;
        self.set_slot(pos, (phi << r) | m);
        if pos == end {
            self.clear_runend(end - 1);
            self.set_runend(end);
        }
        self.len += 1;
        Ok(())
    }

    /// Adds memento `m` to an existing box of quotient `q`, whose run ends
    /// (exclusively) at `run_end`.
    fn box_add(&mut self, q: usize, run_end: usize, bx: &BoxInfo, m: u64) -> Result<(), Error> {
        match bx.kind {
            Kind::Single if m != bx.a => {
                let (lo, hi) = if m < bx.a { (m, bx.a) } else { (bx.a, m) };
                self.open_gap(q, bx.pos + 1, 1)?;
                self.set_slot(bx.pos, (bx.phi << self.r) | lo);
                self.set_slot(bx.pos + 1, hi);
                if bx.pos + 1 == run_end {
                    self.clear_runend(run_end - 1);
                    self.set_runend(run_end);
                }
                Ok(())
            }
            Kind::Multi => self.multi_add(q, run_end, bx, m),
            _ => self.box_add_rewrite(q, run_end, bx, m),
        }
    }

    /// Generic path: decode the box, insert, re-encode.
    fn box_add_rewrite(
        &mut self,
        q: usize,
        run_end: usize,
        bx: &BoxInfo,
        m: u64,
    ) -> Result<(), Error> {
        let mut ms = std::mem::take(&mut self.scratch_ms);
        let mut out = std::mem::take(&mut self.scratch_slots);
        ms.clear();
        out.clear();
        self.decode_box(bx, &mut ms);
        let at = ms.partition_point(|&x| x <= m);
        ms.insert(at, m);
        self.encode_box(bx.phi, &ms, &mut out);
        let delta = out.len() - bx.len;
        let res = if delta > 0 {
            self.open_gap(q, bx.pos + bx.len, delta)
        } else {
            Ok(())
        };
        if res.is_ok() {
            for (i, &v) in out.iter().enumerate() {
                self.set_slot(bx.pos + i, v);
            }
            if delta > 0 && bx.pos + bx.len == run_end {
                self.clear_runend(run_end - 1);
                self.set_runend(run_end + delta - 1);
            }
        }
        self.scratch_ms = ms;
        self.scratch_slots = out;
        res
    }

    /// Adds `m` to a `Multi` box in place, shifting only the cells behind it.
    fn multi_add(&mut self, q: usize, run_end: usize, bx: &BoxInfo, m: u64) -> Result<(), Error> {
        let r = self.r as usize;
        let w = self.w as usize;
        let big = self.mmask as usize;
        let (c, nd) = (bx.count, bx.nd);
        let new_c = c + 1;
        let new_nd = new_c / big + 1;
        let old_tail = bx.len - 2;
        let new_tail = self.tail_slots(new_nd + new_c);
        let delta = new_tail - old_tail;
        if delta > 0 {
            let at = bx.pos + bx.len;
            self.open_gap(q, at, delta)?;
            zero_bits::<1, 0>(&mut self.slots, at * w, delta * w);
            if at == run_end {
                self.clear_runend(run_end - 1);
                self.set_runend(run_end + delta - 1);
            }
        }
        let tb = (bx.pos + 2) * w;
        // Which value enters the tail, and where.
        let (v, idx) = if m < bx.b {
            self.set_slot(bx.pos + 1, m);
            (bx.b, 0)
        } else if m > bx.a {
            self.set_slot(bx.pos, (bx.phi << self.r) | m);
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

    /// Makes room for `t` slots at `pos`, which must lie in (or directly
    /// after) the run of quotient `q`, or be the position of a new run for an
    /// unoccupied `q`. Everything from `pos` up to the `t`-th following empty
    /// slot moves right. Run-end bits inside the gap are cleared; block
    /// offsets and the used-slot count are updated. On failure nothing changes.
    fn open_gap(&mut self, q: usize, pos: usize, t: usize) -> Result<(), Error> {
        let w = self.w as usize;
        if t == 1 {
            let e = self.find_first_empty(pos).ok_or(Error::Full)?;
            if e > pos {
                move_bits::<1, 0>(&mut self.slots, pos * w, (pos + 1) * w, (e - pos) * w);
                move_bits::<2, 1>(&mut self.meta, pos, pos + 1, e - pos);
                self.clear_runend(pos);
            }
            for b in (q >> 6) + 1..=(e >> 6) {
                self.inc_offset(b);
            }
            self.used += 1;
            return Ok(());
        }
        let mut empties = std::mem::take(&mut self.scratch_empties);
        empties.clear();
        let mut x = pos;
        for _ in 0..t {
            match self.find_first_empty(x) {
                Some(e) => {
                    empties.push(e);
                    x = e + 1;
                }
                None => {
                    self.scratch_empties = empties;
                    return Err(Error::Full);
                }
            }
        }
        // The stretch ending at the j-th empty slot absorbs the t - j empties
        // at and after it. Move the last stretch first.
        for j in (0..t).rev() {
            let seg_start = if j == 0 { pos } else { empties[j - 1] + 1 };
            let seg_end = empties[j];
            let shift = t - j;
            if seg_end > seg_start {
                let n = seg_end - seg_start;
                move_bits::<1, 0>(
                    &mut self.slots,
                    seg_start * w,
                    (seg_start + shift) * w,
                    n * w,
                );
                move_bits::<2, 1>(&mut self.meta, seg_start, seg_start + shift, n);
            }
        }
        zero_bits::<2, 1>(&mut self.meta, pos, t);
        // Block b gains one leading spill slot per consumed empty at or past its start.
        for &e in &empties {
            for b in (q >> 6) + 1..=(e >> 6) {
                self.inc_offset(b);
            }
        }
        self.used += t;
        self.scratch_empties = empties;
        Ok(())
    }
}
