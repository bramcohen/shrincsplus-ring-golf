# Share short-set paths between the sieve and the columns

Apply where InteriorBandSieveShortData, SetsData0 through SetsData5
and ColGroups are charged. Preserve the actual list interfaces
to the interleave, Pieces and column proofs. Use only the four
operations of shifting, masking, comparing and list construction
for the main path reader. No new import cycle is necessary.

## Representation

There are 44 pieces. In each piece store the common first arc j
once. For every path store the remaining at most four arcs as
seven-bit fields, least significant first. Store index a as a+1
and pad with zeros. The path fits in 28 bits. For each of the
21 columns store only pairs of a local path position (11 bits)
and a profile index (12 bits), position first in the low bits.
Use pages of 64 records with explicit final count for both streams.

Move profC and profOf from SieveColGroups to a common predecessor
with the original Profile type and namespace. Leave their definitions
unchanged. The existing 3100 profiles alone are **insufficient**.
The only missing value is (3,0,0,[0,0,0,0,0]). Return this literal
at index 3100 in a new reader and use profOf otherwise. The group
data and old profOf callers remain untouched.

For i within a stream of width w take the word at i/64, shift by
w·(i%64), and mask by 2^w−1. The low fields lie strictly below
the shift and higher fields vanish modulo 2^w. This proves the
page lookup identity by quotient and remainder. For paths prepend
j and scan four fields in order, omitting zero and subtracting one
from each positive field. Since arc indices are below 69 this
inverts the encoder. Decode a column entry by direct page lookup
on its local path position and the profile reader. It is important
to index the packed pages here, avoiding traversal of 1500 paths.

Define pc directly by enumerating its positions. Define each sl
as the concatenation of its pieces in increasing order and retain
the c0 through c23 comparisons with chunkA. The original split
theorems now hold by construction with matching association.
Define each L by decoding the 21 column streams and keep every il
and piece check. No equality to the old literals is a premise.
Indeed chunk_eq, slOf_pieces and interleave_sound apply directly
to the checked definitions, so an incorrect encoding must still
pass the original semantic checks. Keep the zero default for
indices beyond the first 24. This is compatible with K1 and K4
as algorithms, but remeasure their joint cost.

## Complete round trip

Run python3 -I -B docs/reduction/scripts/ShortStreams2752.py.
SHA256 692c61dbcc40b3fe780cc66046512ad87cc2e2ddcdc4d3cc5562e6fab5020711.
The script validates every threshold of the original profC lookup,
checks local uniqueness and the bounds on every field, reproduces
all 42806 paths in order and checks every column pair. The original
sl and L expressions alone use 3764532 bytes. Hex pages including
separators take 302295 and 249793 bytes. Allow 28 bytes for the
additional value and 80000 B for readers, wrappers, counts and
proof changes. This leaves 3132416 B conditional saving. It
vanishes when these sources are absent. Do not stack another
compression credit on these lists.

For a high-uncertainty debit charge 200 μs extra per row in
each of two passes covering path and profile access together,
17.1224 CPU s. At 2 ms it is 171.224. Repeated expansion in
Pieces could cost more. No credit for reducing elaboration of
the literals. Test the largest c5 and an il of length 1500 with
all its Pieces consumers in the final layout. No Lean timing yet.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 10.7.5 and 11.6.4 W17.SS | 3 | astra-w17 | ShortStreams2752 full round trip stage 4 | 0 | −3132416 | +17.1224 |
