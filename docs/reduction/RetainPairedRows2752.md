# Sharing the two output flags in the ordinary 2752 Walk

## Approach and estimate

The ordinary rank reader at six or more arrivals uses the free
profile. It has only an empty projection and omits the sign test.
In particular it has no arithmetic dependence on the output flag.
At k=e=l=4, book 4 and an ordinary source, the 96 transitions from
incoming flag zero are 48 identical pairs. Incoming flag one gives
23 pairs. The total saving depends on the proportion of narrow
rows. A count of pairs alone does not measure the change in time.

## Proof and cost

Fix one input group, including its freshness, and put c=k+e+l.
In the wide case the term indexed by the due mask is the same
for both output flags. The only asymmetric filter is at a fresh
start, where tags 0 and 1 on the false output flag are omitted.
Apply that filter before erasing tags at s=c. Thus ordinary wide
inputs always contribute a pair. At a fresh wide input, compare
the two lists after filtering, or leave the fresh row unchanged.
For ordinary wide inputs check equality of the two lists before
using the shared computation. This also checks erasure and repeated
entries, which are significant for the sum.

Give each output coordinate excluding the flag one shared partial
sum. Each verified pair with coefficient v contributes the product
of the mass and v once to this partial sum. At the end of a slice,
add that sum once to each of the two flag-specific rows. Apply
all unpaired terms directly using the original formula. Distributing
the final addition gives the same integer at both flags. Each
partial row is local to one (x,tx) slice and no division is moved
across an addition.

The three full load-ten numerators matched the previous panel run
with pairing enabled. Elapsed time was 63.30 seconds, with 57.77
seconds of user time and 363,708,416 bytes peak resident memory.
This sample was slower than the 59.87 seconds before the change.
Prefer a direct comparison of the group expansion at higher loads
before deciding whether to use it there.

At load 19 a test of 11480 wide input groups compared the full
output dictionaries with both rank caches warm. It used every
(k,e,l) with 6 ≤ e+l ≤ 19−k, both input flags, and every remaining
count from 0 to 19−k−e−l. All tags and transferred counts were zero
and the synthetic mass was 2^2840+345. The ordinary expansion took
0.857 seconds and the paired expansion took 0.426 seconds, with
identical outputs. Use pairing for the larger loads.
