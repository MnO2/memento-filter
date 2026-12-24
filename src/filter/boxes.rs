//! Keepsake boxes: parsing, searching, decoding and encoding the slots of
//! one box. The encoding is described in the [parent module](super).

use super::{BoxInfo, Kind, MementoFilter};
use crate::bits::{get_bits, mask, set_bits};

impl MementoFilter {
    /// Slots needed for a tail of `ncells` cells.
    #[inline(always)]
    pub(super) fn tail_slots(&self, ncells: usize) -> usize {
        (ncells * self.cfg.r as usize).div_ceil(self.w as usize)
    }

    /// First bit, in the slot array, of the tail of the box at slot `pos`. The
    /// maximum and the minimum take the two slots before it.
    #[inline(always)]
    pub(super) fn tail_bit(&self, pos: usize) -> usize {
        (pos + 2) * self.w as usize
    }

    /// Number of cells that the count of a tail of `count` mementos takes: one
    /// for each time it holds `B = 2^r - 1`, and the final digit.
    #[inline(always)]
    pub(super) fn count_digits(&self, count: usize) -> usize {
        count / self.mmask as usize + 1
    }

    /// The `i`-th `r`-bit cell of the tail starting at bit `tail_bit` of the
    /// slot array.
    #[inline(always)]
    pub(super) fn cell(&self, tail_bit: usize, i: usize) -> u64 {
        let r = self.cfg.r;
        get_bits::<1, 0>(&self.slots, tail_bit + i * r as usize, r)
    }

    /// Overwrites the `i`-th cell of the tail starting at bit `tail_bit`.
    #[inline(always)]
    pub(super) fn set_cell(&mut self, tail_bit: usize, i: usize, v: u64) {
        let r = self.cfg.r;
        set_bits::<1, 0>(&mut self.slots, tail_bit + i * r as usize, r, v)
    }

    /// Reads the count at the start of the tail starting at bit `tail_bit` of
    /// the slot array; returns `(count, number_of_digits)`.
    #[inline]
    pub(super) fn read_count(&self, tail_bit: usize) -> (usize, usize) {
        let big = self.mmask;
        let mut c = 0usize;
        let mut i = 0usize;
        loop {
            let d = self.cell(tail_bit, i);
            i += 1;
            if d == big {
                c += big as usize;
            } else {
                return (c + d as usize, i);
            }
        }
    }

    /// Parses the box starting at `pos` in a run ending (exclusively) at
    /// `run_end`. Reads two slots, plus the count digits of a `Multi` box.
    #[inline]
    pub(super) fn parse_box(&self, pos: usize, run_end: usize) -> BoxInfo {
        let s0 = self.slot(pos);
        let phi = s0 >> self.cfg.r;
        let a = s0 & self.mmask;
        if pos + 1 < run_end {
            let s1 = self.slot(pos + 1);
            if s1 <= self.mmask {
                if a < s1 {
                    return BoxInfo {
                        pos,
                        phi,
                        kind: Kind::Pair,
                        len: 2,
                        a,
                        b: s1,
                        count: 0,
                        nd: 0,
                    };
                }
                let (count, nd) = self.read_count(self.tail_bit(pos));
                let len = 2 + self.tail_slots(nd + count);
                return BoxInfo {
                    pos,
                    phi,
                    kind: Kind::Multi,
                    len,
                    a,
                    b: s1,
                    count,
                    nd,
                };
            }
        }
        BoxInfo {
            pos,
            phi,
            kind: Kind::Single,
            len: 1,
            a,
            b: 0,
            count: 0,
            nd: 0,
        }
    }

    /// Index of the first tail memento `>= m` (in `0..=count`).
    #[inline]
    pub(super) fn tail_lower_bound(
        &self,
        tail_bit: usize,
        nd: usize,
        count: usize,
        m: u64,
    ) -> usize {
        let mut lo = 0;
        let mut hi = count;
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.cell(tail_bit, nd + mid) < m {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// Whether the box holds memento `m`.
    pub(super) fn box_contains(&self, bx: &BoxInfo, m: u64) -> bool {
        match bx.kind {
            Kind::Single => bx.a == m,
            Kind::Pair => bx.a == m || bx.b == m,
            Kind::Multi => {
                if m == bx.a || m == bx.b {
                    return true;
                }
                if m < bx.b || m > bx.a {
                    return false;
                }
                let tb = self.tail_bit(bx.pos);
                let i = self.tail_lower_bound(tb, bx.nd, bx.count, m);
                i < bx.count && self.cell(tb, bx.nd + i) == m
            }
        }
    }

    /// Appends the mementos of `bx`, in ascending order, to `out`. Together
    /// with [`encode_box`](Self::encode_box) this is what the invariant
    /// checker holds the in-place edits of the update paths against.
    pub(super) fn decode_box(&self, bx: &BoxInfo, out: &mut Vec<u64>) {
        match bx.kind {
            Kind::Single => out.push(bx.a),
            Kind::Pair => {
                out.push(bx.a);
                out.push(bx.b);
            }
            Kind::Multi => {
                out.push(bx.b);
                let tb = self.tail_bit(bx.pos);
                for i in 0..bx.count {
                    out.push(self.cell(tb, bx.nd + i));
                }
                out.push(bx.a);
            }
        }
    }

    /// Appends the slot encoding of a box with field `phi` and the non-empty
    /// ascending memento list `ms` to `out`.
    pub(super) fn encode_box(&self, phi: u64, ms: &[u64], out: &mut Vec<u64>) {
        let r = self.cfg.r;
        let k = ms.len();
        debug_assert!(k >= 1);
        if k == 1 {
            out.push((phi << r) | ms[0]);
            return;
        }
        if k == 2 && ms[0] < ms[1] {
            out.push((phi << r) | ms[0]);
            out.push(ms[1]);
            return;
        }
        out.push((phi << r) | ms[k - 1]);
        out.push(ms[0]);
        // Tail: count digits, then the middle mementos, as a stream of r-bit cells.
        let w = self.w;
        let wmask = mask(w);
        let big = self.mmask;
        let mut acc: u128 = 0;
        let mut nbits: u32 = 0;
        let mut push_cell = |cell: u64, out: &mut Vec<u64>| {
            acc |= (cell as u128) << nbits;
            nbits += r;
            while nbits >= w {
                out.push((acc as u64) & wmask);
                acc >>= w;
                nbits -= w;
            }
        };
        let mut c = (k - 2) as u64;
        while c >= big {
            push_cell(big, out);
            c -= big;
        }
        push_cell(c, out);
        for &m in &ms[1..k - 1] {
            push_cell(m, out);
        }
        if nbits > 0 {
            out.push(acc as u64);
        }
    }
}
