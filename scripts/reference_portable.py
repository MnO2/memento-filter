#!/usr/bin/env python3
"""Makes the reference implementation's memento.c build on non-x86 machines.

The reference uses x86 inline assembly for popcount and bit scans. This script
writes a copy in which those few helpers call the equivalent compiler builtins
instead (which compile to the same instructions on x86 and to native ones
elsewhere). Nothing else is changed; in particular `select` keeps using the
reference's own table-based fallback, since there is no `pdep` to replace.

    reference_portable.py <memento.c> <output.c>
"""
import re
import sys

source = open(sys.argv[1]).read()


def replace(pattern, replacement, expected, flags=0):
    global source
    source, count = re.subn(pattern, replacement, source, flags=flags)
    if count != expected:
        sys.exit(f"expected {expected} matches of {pattern!r}, found {count}")


ASM_TAIL = r'\s*:\s*\[val\]\s*"\+r"\s*\(val\)\s*:\s*:\s*"cc"\);'
# popcnt(val) and bitrank(val, pos): `asm("popcnt ...")` on a register.
replace(r'asm\("popcnt %\[val\], %\[val\]"' + ASM_TAIL, "val = __builtin_popcountll(val);", 2)
# bitscanreverse(val), only reached for val != 0.
replace(r'asm\("bsr %\[val\], %\[val\]"' + ASM_TAIL, "val = 63 - __builtin_clzll(val);", 1)
# lowbit_position / highbit_position: the non-SSE fallbacks are a select and a
# bit-by-bit loop; give them the single instruction the x86 path gets.
replace(r"#endif\n\treturn _select64\(val, 0\);", "#endif\n\treturn val ? (uint64_t)__builtin_ctzll(val) : 64;", 1)
replace(
    r"    uint64_t res;\n    for \(res = -1; val > 0; val >>= 1\)\n        res\+\+;\n    return res;",
    "    return val ? (uint64_t)(63 - __builtin_clzll(val)) : (uint64_t)-1;",
    1,
)
open(sys.argv[2], "w").write(source)
