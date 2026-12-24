# Design

This document describes the data structure as this crate implements it: how a
key becomes bits in the table, how the operations work, and where the
implementation spends its effort to be fast. The idea is from Eslami and
Dayan's paper ([references](#references)); the slot encoding is this crate's
own and is not compatible with the authors' implementation.

- [The idea](#the-idea)
- [The table](#the-table)
- [Slots and variable-length fingerprints](#slots-and-variable-length-fingerprints)
- [Keepsake boxes](#keepsake-boxes)
- [Canonical form](#canonical-form)
- [Operations](#operations)
- [Space](#space)
- [What makes it fast](#what-makes-it-fast)
- [Differences from the paper and the reference implementation](#differences-from-the-paper-and-the-reference-implementation)

## The idea

A range filter has to answer "is there a key in `[lo, hi]`?" from a small
summary of the keys. Hashing keys, as a Bloom filter does, destroys their
order, so neighbouring keys end up in unrelated places.

A Memento filter hashes only the high bits of a key and keeps the low bits as
they are:

```text
key     = 0x3A   = 0011 1010
prefix  = 0x3    = 0011          hashed
memento = 0xA    =      1010     stored verbatim, r = 4 bits
```

Keys that share a prefix form a *partition* of `2^r` consecutive keys. The
filter hashes the prefix to a position and a short fingerprint, and stores all
mementos of the partition together at that position, next to the fingerprint.
The authors call this group a *keepsake box*.

A range query is cut at partition boundaries. With keys `0x3A` and `0x3C`
stored:

| query | partitions touched | what the filter does | answer |
| --- | --- | --- | --- |
| `[0x35, 0x39]` | `0x3` | finds the box of `0x3`, holding `{A, C}`; nothing in `5..=9` | no |
| `[0x3B, 0x3D]` | `0x3` | same box; `C` is in `B..=D` | maybe |
| `[0x2E, 0x31]` | `0x2`, `0x3` | no box for `0x2`; box of `0x3` has nothing `<= 1` | no |

A range no longer than a partition touches at most two partitions, so it costs
at most two lookups, each of which reads a few adjacent slots. The only source
of error is a prefix whose hash collides with the hash of a stored prefix. How
keys and queries are distributed does not matter.

## The table

Underneath is a Rank-and-Select Quotient Filter (Pandey et al.). A prefix is
hashed to 64 bits with a seeded MurmurHash3 finalizer:

```text
hash(prefix) = ........ ffffffffff qqqqqqqqqqqqqqqq
                        fingerprint     quotient
                         (f bits)       (Q bits)
```

The quotient is the *canonical slot* of the prefix; the table has `2^Q` of
them. All entries with the same quotient are stored contiguously, as a *run*.
Runs are kept in quotient order. A run starts at its own quotient if that slot
is free and otherwise right after the previous run, so a busy region pushes
later runs to the right:

```text
slot       0    1    2    3    4    5    6    7
occupied   .    1    1    .    .    1    .    .     quotients 1, 2 and 5 have a run
runend     .    .    1    1    .    1    .    .     slots 2, 3 and 5 end a run
contents   .   [ run 1 ] [r.2]  .  [r.5]  .    .
```

Two bitmaps are enough to find any run. `occupied[q]` says that quotient `q`
has a run, and `runend[i]` that slot `i` is the last slot of some run. The run
of `q` ends at the `rank(occupied, q)`-th set bit of `runend`, because runs are
in quotient order. It starts at `q` or right after the previous run's end,
whichever is later.

Counting from the start of the table would be slow, so the table is cut into
blocks of 64 slots, and each block stores an *offset*: how many of its first
slots belong to runs of earlier blocks. A lookup then needs one popcount, one
`select` within a word or two, and usually nothing else.

Two choices differ from the textbook structure:

- **No wrap-around.** Runs pushed past slot `2^Q - 1` continue into spare
  slots (`10·sqrt(2^Q)` of them, at least 64) instead of wrapping to slot 0.
- **16-bit offsets.** A keepsake box can be thousands of slots long, which
  overflows an 8-bit offset. Offsets are 16 bits, and the rare offset that
  does not fit lives in a side table.

## Slots and variable-length fingerprints

A slot is `f + 1 + r` bits: a *field* of `f + 1` bits above a memento of `r`
bits.

```text
 f + 1 bits        r bits
┌───────────────┬───────────┐
│     field     │  memento  │
└───────────────┴───────────┘
```

The field holds the fingerprint. When the table doubles, the quotient gets one
bit longer, and that bit has to come from somewhere: each entry gives up the
lowest bit of its fingerprint (this is InfiniFilter's technique). Entries of
different ages therefore have fingerprints of different lengths, and the field
has to say how long its fingerprint is. It does so with a marker bit: the
fingerprint bits, then a 1, then zeros.

```text
f = 4               field     fingerprint
fresh entry         b3 b2 b1 b0 1     4 bits
after 1 expansion   b3 b2 b1  1 0     3 bits
after 2 expansions  b3 b2  1  0 0     2 bits
after 4 expansions   1  0  0  0 0     none left: matches every query
```

A stored field matches a query if the query's fingerprint, cut to the stored
length, is equal. This costs one shift and one comparison:
`(query_field << age) & mask == stored_field`, where `age` is the number of
trailing zeros of the stored field.

A field is never zero. A slot with a zero field is therefore free to mean
something else: it continues the box that started before it.

## Keepsake boxes

All entries of a run with the same field share one box. With mementos sorted
as `m_1 <= m_2 <= ... <= m_k`, a box is laid out as follows.

```text
k = 1            [ phi | m_1 ]

k = 2, m_1 < m_2 [ phi | m_1 ] [ 0 | m_2 ]

otherwise        [ phi | m_k ] [ 0 | m_1 ] [ tail ................ ]
                         max         min     count, m_2, ..., m_(k-1)
```

The second slot of a box has a zero field, which is how the parser knows the
box goes on. The order of the first two mementos tells the last two shapes
apart: ascending means "a pair", anything else means "maximum, minimum, and a
tail follows".

The *tail* is a sequence of `r`-bit cells packed back to back across the
following slots, ignoring slot boundaries. It holds the number of mementos in
the tail, then those mementos in ascending order. The count is written in
cells too: a cell with all bits set (`B = 2^r - 1`) means "add `B` and read on",
any other cell is the last digit.

```text
r = 4 (B = 15), mementos {1, 3, 3, 7, 9, 12}

[ phi | 12 ] [ 0 | 1 ]   cells: 4   3   3   7   9
                                │   └── the four mementos between min and max
                                └────── count = 4

count 15  ->  cells 15, 0          count 37  ->  cells 15, 15, 7
```

Keeping the minimum and maximum up front pays off in queries. A query that
covers a whole partition, or its beginning or end (the two halves of a range
that straddles a boundary), is answered from the first two slots. Only a query
that lies strictly between the minimum and the maximum has to look into the
tail, where a binary search finds the first memento `>= lo`.

Tail slots are raw bits and do not identify themselves, so a run is always
parsed from its start. A lookup that does not match a box skips it by reading
its count.

## Canonical form

Boxes of a run are ordered by field. Unused slots and the unused bits at the
end of a tail are zero. Together with the layout rules above this makes the
whole table a function of *what* is stored, not of the order in which it was
inserted and deleted: the same multiset of `(quotient, field, memento)`
entries always produces the same bits.

This is what makes the implementation testable against a specification. The
Lean model computes the table from the multiset directly; the implementation
edits the table in place; the two have to agree on every bit after every
operation. See [verification.md](verification.md).

## Operations

**Query.** `may_contain_range(lo, hi)` probes the partition of `lo` for
mementos `>= lo`, the partition of `hi` for mementos `<= hi`, and every
partition in between for anything at all. If `lo` and `hi` share a partition
there is one probe for mementos in between. A probe hashes the prefix, checks
the occupied bit, finds the run and walks its boxes. Ranges that span more
than `max_range_probes` partitions (256 by default) are not probed one by one:
the filter answers "maybe" unless it is empty.

**Insert.** The filter looks in the run for a box with exactly the new entry's
field. If there is one, the memento is added to it; otherwise a new one-slot
box is placed where it keeps the run ordered. Either way the run may need more
slots. They are taken from the nearest free slots to the right, and everything
in between shifts over, as in any quotient filter. The distance to a free slot
climbs steeply beyond a load of about 0.95, which is where the table doubles by
default; a table that cannot double keeps accepting keys, but ever more slowly.
A new entry never joins a box with a shorter fingerprint, even if it matches:
boxes are keyed by the exact field.

**Remove.** The filter collects the boxes whose field matches the key and
which hold its memento, and removes the memento from the one with the
*longest* fingerprint. Freed slots are given back and everything displaced
moves back, so the table is exactly what it would be had the key never been
inserted. The choice of box matters. Suppose key A was inserted long ago and
its entry is down to a 2-bit fingerprint, and key B, inserted recently with a
10-bit fingerprint, happens to agree with A on those 2 bits and on the
memento. Both entries match B. Removing B has to take B's own, longer entry:
taking A's would leave A without any entry, which is a false negative. The
Lean proof of this rule (`Tracks.remove`) is why the implementation does it
this way.

**Expand.** The table doubles. Each entry's new quotient is its old quotient
with the lowest fingerprint bit added on top, and the field shifts to drop
that bit. Entries of one old run thus split between two new runs, one in each
half of the new table, and boxes move as a whole. The new table is written
front to back in two passes over the old one. Expansion fails, changing
nothing, if some entry has no fingerprint bit left, or if the quotient and a
fresh fingerprint already use all 64 bits of the hash.

## Space

A slot costs `f + 1 + r` bits and each slot carries 2.25 bits of metadata (two
bitmap bits and a sixteenth of a 16-bit block offset), so

```text
bits per slot = f + r + 3.25
```

How many slots a key needs depends on how many keys share its partition:

| keys in the partition | slots | bits per key at 90% load, `f = 10`, `r = 8` |
| ---: | --- | ---: |
| 1 | 1 | 23.6 |
| 2 | 2 | 23.6 |
| 10 | 2 + ⌈9·r / (f + 1 + r)⌉ = 6 | 14.2 |
| 100 | 2 + ⌈99·r / (f + 1 + r)⌉ = 44 | 10.4 |

A box can also take more slots than it has keys. Two copies of one key take
three slots, because equal mementos do not fit the two-slot shape, and three
keys take four if `r > f + 1`, because their two tail cells then need two
slots. Two equal keys, at 1.5 slots per key, are the worst case.

For large partitions the cost approaches `r` bits per key, because a tail cell
is just a memento. The spare slots at the end of the table add `10/sqrt(2^Q)`
relative overhead: 1% at a million slots.

## What makes it fast

These are the places where the implementation does something other than the
obvious, each because a profile said so.

- **Metadata in one cache line.** The occupied and run-end words of a block
  are interleaved in one array, so finding a run touches one cache line of
  metadata, plus the offsets array.
- **Free slots by popcount.** An insert has to find the next free slot to the
  right. Instead of locating the end of each run on the way with `select`, it
  counts the runs that have started but not ended before a position (two
  popcounts) and jumps that far: every such run needs at least one more slot.
  This is the counting quotient filter's technique.
- **Deletes move bits in bulk.** Removing a slot shifts the rest of the
  cluster left with one overlapping bit-range move per array, rather than slot
  by slot.
- **Long boxes are edited in place.** Adding to or removing from a box with a
  tail shifts only the tail cells behind the affected memento. The box is not
  decoded and re-encoded.
- **`select` without a loop.** Selecting the k-th set bit of a word uses
  `pdep` where the CPU has it (x86-64 with BMI2) and a broadword computation
  with one table lookup elsewhere.
- **Overlapping cache misses.** In a table larger than the cache, a lookup
  misses twice: on the metadata, then on the slots. When the slot array is at
  least 4 MiB, a query reads the canonical slot right after checking the
  occupied bit, before it knows where the run starts. The run almost always
  begins in that cache line, and the processor issues the load while it is
  still working on the metadata, so the two misses overlap.
- **No allocation on the update path.** Every change to a box is made in
  place, so an insert or remove needs no buffers.

## Differences from the paper and the reference implementation

- **Slot encoding.** The keepsake box layout described here (minimum and
  maximum first, count in base `2^r - 1`, tail packed across slots) and the
  marker-bit field are this crate's. The tables of the two implementations are
  not interchangeable.
- **One more bit per slot.** The reference implementation's slots are `f + r`
  bits wide and its block offsets 8 bits. This crate spends one more bit per
  slot on the marker and uses 16-bit offsets, which makes its tables 5 to 7%
  larger at equal fingerprint length. Seen the other way, at equal memory the
  reference has one more fingerprint bit and half the false positive rate
  ([measured](benchmarks.md#space-and-false-positive-rate)).
- **Bounded growth.** The paper removes the limit on expansion by moving
  entries whose fingerprints are used up into a chain of secondary filters.
  This crate does not implement the chain: a filter can grow by a factor of
  `2^f` relative to its oldest entry, and `expand` reports an error beyond
  that.
- **Not implemented:** bulk loading, merging, iteration over the stored keys
  and internal locking, which the reference implementation has, and
  serialization.
- **No wrap-around**, as described above.

## References

- Navid Eslami and Niv Dayan. *Memento Filter: A Fast, Dynamic, and Robust
  Range Filter.* SIGMOD 2025. [arXiv:2408.05625](https://arxiv.org/abs/2408.05625).
  Reference implementation: <https://github.com/n3slami/Memento_Filter>.
- Prashant Pandey, Michael A. Bender, Rob Johnson and Rob Patro. *A
  General-Purpose Counting Filter: Making Every Bit Count.* SIGMOD 2017. (The
  rank-and-select quotient filter and the counting quotient filter.)
- Niv Dayan, Ioana Bercea, Pedro Reviriego and Rasmus Pagh. *InfiniFilter:
  Expanding Filters to Infinity and Beyond.* SIGMOD 2023. (Variable-length
  fingerprints.)
- Sebastiano Vigna. *Broadword Implementation of Rank/Select Queries.* WEA 2008.
