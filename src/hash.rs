//! The hash function applied to key prefixes.

/// The 64-bit finalizer of MurmurHash3 (`fmix64`): a bijection on `u64` with
/// full avalanche.
///
/// The filter hashes a prefix as `mix64(prefix ^ seed)` and takes the
/// quotient from the low bits and the fingerprint from the bits above. The
/// Lean executable model (`lean/Main.lean`) implements the same function, so
/// that both lay out the same table.
#[inline(always)]
pub fn mix64(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    x ^= x >> 33;
    x
}
