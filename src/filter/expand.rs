//! Expansion: doubling the table.
//!
//! With one more quotient bit, an entry's new quotient is its old one plus,
//! as the new top bit, the lowest bit of its fingerprint; the fingerprint
//! loses that bit. Entries of an old run therefore split between two new
//! runs, and the new table can be written front to back in two passes over
//! the old one. Keepsake boxes move as a whole: only the field in the first
//! slot changes.

use super::MementoFilter;
use crate::bits::copy_bits;
use crate::error::Error;

impl MementoFilter {
    /// Whether every entry has a fingerprint bit, and the hash a quotient bit,
    /// left for another doubling.
    pub(super) fn can_expand(&self) -> bool {
        self.exhausted == 0 && self.qbits + self.f < 64
    }

    /// Doubles the number of canonical slots. Every entry moves one
    /// fingerprint bit into its quotient, so entries keep their identity but
    /// their fingerprints shorten by one bit; entries inserted afterwards get
    /// full-length fingerprints again.
    ///
    /// [`insert`](Self::insert) calls this on its own unless the filter was
    /// built with [`auto_expand(false)`](crate::Builder::auto_expand). The
    /// cost is linear in the size of the table.
    ///
    /// # Errors
    ///
    /// The filter is unchanged if this fails, with
    ///
    /// * [`Error::FingerprintExhausted`] if some entry has no fingerprint bit
    ///   left to give;
    /// * [`Error::QuotientLimit`] if the hash has no bits left for a longer
    ///   quotient, or the memory for the larger table cannot be allocated;
    /// * [`Error::Full`] if the runs at the end of the table do not fit the
    ///   spare slots of the larger table. The larger table has more of them
    ///   and its runs are shorter, so this is not expected to happen.
    pub fn expand(&mut self) -> Result<(), Error> {
        if self.qbits + self.f >= 64 {
            return Err(Error::QuotientLimit);
        }
        if self.exhausted > 0 {
            return Err(Error::FingerprintExhausted);
        }
        let mut nf =
            Self::alloc(self.config(), self.qbits + 1).map_err(|_| Error::QuotientLimit)?;
        let r = self.r;
        let w = self.w as usize;
        let mut boxes: Vec<(u64, usize, usize)> = Vec::new();
        let mut cursor = 0usize;
        // Entries whose lowest fingerprint bit is 0 stay at their quotient,
        // the others move up by `nslots`; one pass over the old table each.
        for pass in 0..2u64 {
            for (q, start, end) in self.runs() {
                boxes.clear();
                let mut pos = start;
                while pos < end {
                    let bx = self.parse_box(pos, end);
                    let age = bx.phi.trailing_zeros();
                    let bits = bx.phi >> (age + 1);
                    if bits & 1 == pass {
                        let phi = ((bits >> 1) << (age + 2)) | (1 << (age + 1));
                        boxes.push((phi, pos, bx.len));
                        nf.exhausted += usize::from(age + 1 == self.f);
                    }
                    pos += bx.len;
                }
                if boxes.is_empty() {
                    continue;
                }
                boxes.sort_unstable_by_key(|b| b.0);
                let nq = q | ((pass as usize) << self.qbits);
                let run_start = nq.max(cursor);
                let total: usize = boxes.iter().map(|b| b.2).sum();
                if run_start + total > nf.xnslots {
                    return Err(Error::Full);
                }
                let mut p = run_start;
                for &(phi, pos, len) in &boxes {
                    let head = self.slot(pos);
                    nf.set_slot(p, (phi << r) | (head & self.mmask));
                    copy_bits(
                        &self.slots,
                        (pos + 1) * w,
                        &mut nf.slots,
                        (p + 1) * w,
                        (len - 1) * w,
                    );
                    p += len;
                }
                nf.set_occupied(nq);
                nf.set_runend(p - 1);
                nf.used += total;
                cursor = p;
            }
        }
        nf.len = self.len;
        nf.rebuild_offsets();
        nf.scratch_ms = std::mem::take(&mut self.scratch_ms);
        nf.scratch_slots = std::mem::take(&mut self.scratch_slots);
        nf.scratch_empties = std::mem::take(&mut self.scratch_empties);
        *self = nf;
        Ok(())
    }
}
