//! Bit-level primitives shared by the filter: packed bit-field access over
//! `u64` word arrays, overlapping bit-range moves, and `select` on a word.
//!
//! All array functions are generic over a *stride* `S` and *offset* `O`: logical
//! word `i` lives at `words[i * S + O]`. The slot array uses `S = 1, O = 0`; the
//! run-end bitmap is interleaved with the occupied bitmap (`S = 2, O = 1`) so
//! that both metadata words of a block share a cache line.
//!
//! Every array is allocated with one trailing padding word (per stride) so that
//! reads and writes of a field may unconditionally touch the following word.

/// Mask with the low `n` bits set, for `1 <= n <= 64`.
#[inline(always)]
pub(crate) const fn mask(n: u32) -> u64 {
    debug_assert!(n >= 1 && n <= 64);
    u64::MAX >> (64 - n)
}

/// Read `len` bits (1..=64) starting at bit `pos`.
#[inline(always)]
pub(crate) fn get_bits<const S: usize, const O: usize>(words: &[u64], pos: usize, len: u32) -> u64 {
    let w = (pos >> 6) * S + O;
    let s = (pos & 63) as u32;
    let lo = words[w] >> s;
    // `(x << 1) << (63 - s)` is `x << (64 - s)` with the `s == 0` case yielding 0.
    let hi = (words[w + S] << 1) << (63 - s);
    (lo | hi) & mask(len)
}

/// Write the low `len` bits (1..=64) of `val` at bit `pos`. `val` must fit in `len` bits.
#[inline(always)]
pub(crate) fn set_bits<const S: usize, const O: usize>(
    words: &mut [u64],
    pos: usize,
    len: u32,
    val: u64,
) {
    let m = mask(len);
    debug_assert!(val & !m == 0);
    let w = (pos >> 6) * S + O;
    let s = (pos & 63) as u32;
    if s == 0 && len == 64 {
        words[w] = val;
        return;
    }
    words[w] = (words[w] & !(m << s)) | (val << s);
    let mh = (m >> 1) >> (63 - s);
    if mh != 0 {
        words[w + S] = (words[w + S] & !mh) | ((val >> 1) >> (63 - s));
    }
}

/// `memmove` on bits: copy `len` bits from bit offset `src` to bit offset `dst`
/// within the same array. The ranges may overlap.
pub(crate) fn move_bits<const S: usize, const O: usize>(
    words: &mut [u64],
    src: usize,
    dst: usize,
    len: usize,
) {
    if len == 0 || src == dst {
        return;
    }
    if dst > src {
        // Copy from the top down. The first chunk is sized so that every later
        // chunk ends on a destination word boundary.
        let tail = (dst + len) & 63;
        let mut n = if tail == 0 { 64 } else { tail };
        if n > len {
            n = len;
        }
        let mut rem = len;
        loop {
            rem -= n;
            let v = get_bits::<S, O>(words, src + rem, n as u32);
            set_bits::<S, O>(words, dst + rem, n as u32, v);
            if rem == 0 {
                break;
            }
            n = rem.min(64);
        }
    } else {
        // Copy from the bottom up, aligning chunk starts to destination words.
        let mut n = (64 - (dst & 63)).min(len);
        let mut done = 0;
        loop {
            let v = get_bits::<S, O>(words, src + done, n as u32);
            set_bits::<S, O>(words, dst + done, n as u32, v);
            done += n;
            if done == len {
                break;
            }
            n = (len - done).min(64);
        }
    }
}

/// Copy `len` bits between two distinct stride-1 arrays.
pub(crate) fn copy_bits(src: &[u64], src_pos: usize, dst: &mut [u64], dst_pos: usize, len: usize) {
    let mut done = 0;
    while done < len {
        let n = (len - done).min(64);
        let v = get_bits::<1, 0>(src, src_pos + done, n as u32);
        set_bits::<1, 0>(dst, dst_pos + done, n as u32, v);
        done += n;
    }
}

/// Clear `len` bits starting at bit `pos`.
pub(crate) fn zero_bits<const S: usize, const O: usize>(words: &mut [u64], pos: usize, len: usize) {
    let mut done = 0;
    while done < len {
        let p = pos + done;
        let n = (64 - (p & 63)).min(len - done);
        let w = (p >> 6) * S + O;
        if n == 64 {
            words[w] = 0;
        } else {
            words[w] &= !(mask(n as u32) << (p & 63));
        }
        done += n;
    }
}

/// Index of the first set bit at position `>= from`, scanning at most up to
/// (and excluding) bit `limit`. Returns `None` if there is none.
#[inline]
pub(crate) fn next_set_bit<const S: usize, const O: usize>(
    words: &[u64],
    from: usize,
    limit: usize,
) -> Option<usize> {
    if from >= limit {
        return None;
    }
    let mut wi = from >> 6;
    let last = (limit - 1) >> 6;
    let mut word = words[wi * S + O] & (u64::MAX << (from & 63));
    loop {
        if word != 0 {
            let p = (wi << 6) + word.trailing_zeros() as usize;
            return if p < limit { Some(p) } else { None };
        }
        if wi == last {
            return None;
        }
        wi += 1;
        word = words[wi * S + O];
    }
}

const fn build_select_table() -> [u8; 2048] {
    let mut t = [0u8; 2048];
    let mut byte = 0usize;
    while byte < 256 {
        let mut k = 0usize;
        let mut bit = 0usize;
        while bit < 8 {
            if (byte >> bit) & 1 == 1 {
                t[(k << 8) | byte] = bit as u8;
                k += 1;
            }
            bit += 1;
        }
        byte += 1;
    }
    t
}

/// `SELECT_IN_BYTE[(k << 8) | b]` is the position of the `k`-th (0-based) set bit of byte `b`.
static SELECT_IN_BYTE: [u8; 2048] = build_select_table();

/// Position of the `k`-th (0-based) set bit of `x`. Requires `k < x.count_ones()`.
#[inline(always)]
pub(crate) fn select64(x: u64, k: u32) -> u32 {
    debug_assert!(k < x.count_ones());
    #[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
    {
        // SAFETY: guarded by the compile-time `bmi2` target feature.
        #[allow(unsafe_code)]
        unsafe {
            core::arch::x86_64::_pdep_u64(1u64 << k, x).trailing_zeros()
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "bmi2")))]
    {
        select64_portable(x, k)
    }
}

/// Broadword select (Vigna), with a byte lookup for the final step.
#[inline(always)]
#[allow(dead_code)]
pub(crate) fn select64_portable(x: u64, k: u32) -> u32 {
    const L8: u64 = 0x0101_0101_0101_0101;
    const H8: u64 = 0x8080_8080_8080_8080;
    // Per-byte popcounts, then prefix sums: byte i of `sums` = popcount of bytes 0..=i.
    let mut s = x - ((x >> 1) & 0x5555_5555_5555_5555);
    s = (s & 0x3333_3333_3333_3333) + ((s >> 2) & 0x3333_3333_3333_3333);
    s = (s + (s >> 4)) & 0x0f0f_0f0f_0f0f_0f0f;
    let sums = s.wrapping_mul(L8);
    // Bytes whose prefix sum is <= k form a prefix; their number is the target byte index.
    let geq = (((k as u64) * L8) | H8).wrapping_sub(sums) & H8;
    let place = geq.count_ones() * 8;
    let byte_rank = (k as u64) - (((sums << 8) >> place) & 0xff);
    place + SELECT_IN_BYTE[(((x >> place) & 0xff) | (byte_rank << 8)) as usize] as u32
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rng(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn naive_get(bits: &[bool], pos: usize, len: usize) -> u64 {
        (0..len).fold(0u64, |acc, i| acc | ((bits[pos + i] as u64) << i))
    }

    fn to_words<const S: usize, const O: usize>(bits: &[bool], fill: u64) -> Vec<u64> {
        let n = bits.len().div_ceil(64) + 1;
        let mut w = vec![fill; n * S];
        for i in 0..n {
            w[i * S + O] = 0;
        }
        for (i, &b) in bits.iter().enumerate() {
            if b {
                w[(i >> 6) * S + O] |= 1 << (i & 63);
            }
        }
        w
    }

    fn check_eq<const S: usize, const O: usize>(words: &[u64], bits: &[bool], fill: u64) {
        let expect = to_words::<S, O>(bits, fill);
        assert_eq!(words, &expect[..]);
    }

    #[test]
    fn select_matches_naive() {
        let mut st = 1;
        for round in 0..20_000 {
            let mut x = rng(&mut st);
            if round % 3 == 0 {
                x &= rng(&mut st);
            }
            if round % 7 == 0 {
                x &= rng(&mut st) & rng(&mut st);
            }
            let mut k = 0;
            for bit in 0..64 {
                if (x >> bit) & 1 == 1 {
                    assert_eq!(select64_portable(x, k), bit);
                    assert_eq!(select64(x, k), bit);
                    k += 1;
                }
            }
        }
        assert_eq!(select64_portable(u64::MAX, 63), 63);
        assert_eq!(select64_portable(1 << 63, 0), 63);
        assert_eq!(select64_portable(1, 0), 0);
    }

    fn get_set_roundtrip<const S: usize, const O: usize>() {
        let mut st = 7;
        let nbits = 64 * 9;
        let mut bits = vec![false; nbits];
        let mut words = to_words::<S, O>(&bits, 0xDEAD_BEEF);
        for _ in 0..20_000 {
            let len = (rng(&mut st) % 64 + 1) as usize;
            let pos = (rng(&mut st) as usize) % (nbits - len + 1);
            let val = rng(&mut st) & mask(len as u32);
            set_bits::<S, O>(&mut words, pos, len as u32, val);
            for i in 0..len {
                bits[pos + i] = (val >> i) & 1 == 1;
            }
            let len2 = (rng(&mut st) % 64 + 1) as usize;
            let pos2 = (rng(&mut st) as usize) % (nbits - len2 + 1);
            assert_eq!(
                get_bits::<S, O>(&words, pos2, len2 as u32),
                naive_get(&bits, pos2, len2)
            );
        }
        check_eq::<S, O>(&words, &bits, 0xDEAD_BEEF);
    }

    #[test]
    fn get_set_stride1() {
        get_set_roundtrip::<1, 0>();
    }

    #[test]
    fn get_set_stride2() {
        get_set_roundtrip::<2, 1>();
    }

    fn move_zero<const S: usize, const O: usize>() {
        let mut st = 99;
        let nbits = 64 * 7;
        let mut bits: Vec<bool> = (0..nbits).map(|_| rng(&mut st) & 1 == 1).collect();
        let mut words = to_words::<S, O>(&bits, 0x1234);
        for round in 0..20_000 {
            let len = (rng(&mut st) as usize) % 200;
            let src = (rng(&mut st) as usize) % (nbits - len + 1);
            let dst = (rng(&mut st) as usize) % (nbits - len + 1);
            if round % 5 == 0 {
                zero_bits::<S, O>(&mut words, src, len);
                bits[src..src + len].fill(false);
            } else {
                move_bits::<S, O>(&mut words, src, dst, len);
                bits.copy_within(src..src + len, dst);
            }
            if round % 64 == 0 {
                check_eq::<S, O>(&words, &bits, 0x1234);
            }
            let from = (rng(&mut st) as usize) % nbits;
            let limit = from + (rng(&mut st) as usize) % (nbits - from + 1);
            let expect = (from..limit).find(|&i| bits[i]);
            assert_eq!(next_set_bit::<S, O>(&words, from, limit), expect);
        }
        check_eq::<S, O>(&words, &bits, 0x1234);
    }

    #[test]
    fn move_zero_stride1() {
        move_zero::<1, 0>();
    }

    #[test]
    fn move_zero_stride2() {
        move_zero::<2, 1>();
    }

    #[test]
    fn copy_between_arrays() {
        let mut st = 5;
        let nbits = 64 * 5;
        let src_bits: Vec<bool> = (0..nbits).map(|_| rng(&mut st) & 1 == 1).collect();
        let src = to_words::<1, 0>(&src_bits, 0);
        for _ in 0..2000 {
            let mut dst_bits: Vec<bool> = (0..nbits).map(|_| rng(&mut st) & 1 == 1).collect();
            let mut dst = to_words::<1, 0>(&dst_bits, 0);
            let len = (rng(&mut st) as usize) % 250;
            let sp = (rng(&mut st) as usize) % (nbits - len + 1);
            let dp = (rng(&mut st) as usize) % (nbits - len + 1);
            copy_bits(&src, sp, &mut dst, dp, len);
            dst_bits[dp..dp + len].copy_from_slice(&src_bits[sp..sp + len]);
            check_eq::<1, 0>(&dst, &dst_bits, 0);
        }
    }
}
