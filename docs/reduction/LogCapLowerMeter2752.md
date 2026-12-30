# Lower search charges at 2,752

## Approach and estimate

Use sibling pairs for the paid lower trees. The installed
schedule has equal capacities at both children even at the
HT1 modulus change. For the parents from 1 through count/2−1,
write d for the size of either child, C for the sum of 2d
and P for the sum of d². Directly summing the constant intervals
in LogHeap.schedule gives the following totals.

| Layer | C | P | Root child |
|---|---:|---:|---:|
| HT0 | 98224 | 162441248 | 11800 |
| HT1 | 101520 | 108655362 | 9270 |
| HT2 | 101064 | 144058636 | 10988 |

## Proof

At each deeper pair bill 4 per partner inspected and seven
per earlier record visited during production on either side.
The even and odd draw lengths are k and k+1 at positions
2k and 2k+1. Their successive base indices k² and k²+k
end at d². Retaining the next index on resumption gives at
most d² total partner inspections. Inserting at current length i
accounts for at most i earlier visits. Twice the accumulated
visits through length n are at most n(n−1). For the two
children together this yields at most d(d−1). Thus 11d²
suffices including the case of a last unfinished scan.

In the root pair charge instead 10 per comparison and at most
256 comparisons per pending record, including a failing last
one. This contributes at most 5120d. Orientation is already
covered by the reserve of [OfferReserve](LogCapOfferReserve2752.md).
Allow 764 ordinary and two blocks per slot for all linear work,
including installation. The combined bound is exactly the
work and block allowance before the first offer in
SignLogOfferSupply2752. The row sums are independent of the hash.

## Lean cost

Prove the sum rule once for a constant interval and use each
interval once with an arbitrary weight. Check only the capacity
field on the bounded index types. Keep the budget combination
at symbolic layer and use the three sum identities at the end.
