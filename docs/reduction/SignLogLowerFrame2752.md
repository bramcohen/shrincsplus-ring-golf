# Lower path memory at a failure site

## Approach

Carry the existing route frame for the saved top path and a separate
equality for each of the 27 log words. The separation lets proofs using
the original retained region continue to apply.

## Estimate

The last log address is 0x582d0. All 27 are below the lowest reveal
base 0x70678 and below the path output region. The leaf builder protects
the interval from 0x6210 to 0x80000, which includes the entire log.
The two saved path intervals also fit in protected ranges.

## Proof

The common frame composes by transitivity. On a leaf pass use the
builder's fixed memory result. On a successful handoff use the route
frame for the old words and check the additional addresses against the
five excluded path slots, pad and reveal interval. At a miss the two
bitmaps come from the route frame, the log from the additional equalities,
and the packed position from the route fields. Combining these with
the restored stack pointer, exit link, PC and 45 steps of headroom gives
the failure prefix. This supplies frame lemmas for individual blocks.
It still requires a path through the intervening search code.
