# Exact packing for LateDirect

## Approach

Keep the frame, charge and rate accessors unchanged. Use Mathlib's existing
`eval%` to supply Nat literals before the direct checks run. This only changes
the data presented to the checks. The checks still prove the bounds.

## Estimate

Measured by Python byte counts on the tables and frames from bundle
`10e39834318fe691d0337d35346a7355fdb565a2`, the source for these files
occupies 3,585,370 bytes. Estimated package gain is smaller than the raw
reduction because the package also recodes long hexadecimal literals.

## Worked encoding

Use little-endian fields. The first ten bits give the number of slots.
Group up to 64 consecutive slots of the same width (19 for charges and
paired frame halves, 28 for heads, 21 for rates). Within each group retain
zero and one as codes. Subtract the least ordinary value minus two from
ordinary values. Thus the least ordinary code is two and the inverse adds
the offset exactly when the code is at least two. A group without ordinary
values has offset zero. Store the offset in the original width, the code
width in five bits and a presence-mode flag in one bit. In presence mode
a single bit precedes each nonzero code and zero uses only a zero bit.
The mode is chosen when omitting the zero payloads saves more bits than
the flags cost. Read the resulting natural number in radix 85. No
leading-zero convention is needed since the slot count bounds the loop.

## Replay

Run `python3 -I -B docs/reduction/scripts/late_direct_codec.py`. The measured
concatenation SHA-256 of the original tables followed by frames in ascending
load order is
`8ed85294c5aacdb32af4c4536d12d880c6260cffd75e6d6b2f94240ed6310221`.
The replay unpacks the files, hashes the original source and checks exact
regeneration. Measured by this replay, 2,067 replaced literals give
2,035,748 source bytes excluding the decoder. Whole-package size, time
and memory remain unmeasured.

The decoder measures 1,255 source bytes with `wc -c`, for a measured net
source reduction of 1,548,367 bytes before packaging. To reproduce the
pinned Lean probe from the repository root with dependencies on LEAN_PATH:

```sh
python3 tools/build.py LateDirectCodec LateDirectTables
python3 -I -B docs/reduction/scripts/late_direct_codec.py --lean > /tmp/VerifyDirect.lean
LEAN_PATH="$PWD/.build:$LEAN_PATH" lean -j2 /tmp/VerifyDirect.lean
```

All 2,067 literal equalities passed by reflexivity in the pinned Lean probe.
The examples were compared as a multiset against an independent extraction
using the original hexadecimal tokens in the bundle files. This test covers
the data replacement. The downstream proof build is a separate check.
