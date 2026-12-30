# Upper replay for the reachable rear ticket maximum

## What the comparison tests

Use [GroupedPair](Uniform2754WorkerThreeGroupedPair2752.md) with
the same reachable indices as the rear book, a finer fee grid and
all other upper roundings unchanged. This checks the strict per-load
comparison against pairTicks with integers. It is an upper estimate of
commonPairRowP intPrices, not the less rounded sum reported in
[TicketChainBound](TicketChainBound2752.md) §4. The Python comparison
is independent evidence. The Lean numerical certificate remains open.

## Reachable indices

For q≥13, limitOf q h is h for h≤5 and at least ten otherwise.
Taking the isolated class caps that value at eleven. Non-isolated
classes have index zero. The first component of lastKey is therefore
zero or one on a query. An isolated index from six to nine has first
component at least eight and cannot be in the same pool. An allowed
non-isolated index is zero. This proves the filter for the pooled
part of zMax. At q=h=6,7,8,9 the minimum with q can return h. The
unpooled part of zMax retains those cases. The Python book uses
precisely the image of the capped indices for isolated masks. For
non-isolated masks the key stays at zero.

## Precision

In the integer contraction replace the fee shift 64+5s+2p+8y
by 112+5s+2p+8y, in both the ordinary and empty fee. For each
nonnegative real x the ceiling of 2^48 x lies between 2^48 x and
2^48 times the ceiling of x. Thus each finer fee is still an upper
bound, and its integer increases by at most a factor 2^48. Each
summand contains exactly one fee. Every bound on the packed product
therefore increases by at most this factor. Use 560-bit digits and
the 142-bit individual fee test. Keep the final multiplier 2^(512−E)
unchanged. After division by 2^560 the net effect is to divide the
fine fee integer by the extra 2^48. The comparison is strict when

    pairTicks[q−1] 2^560 − 10^6 z > 0.

Run scripts/RetainReachPrice2752.py, optionally with --load q.
The last column gives the margin in millionths of one µG. Displayed
decimals do not enter the check.

## Replay result

The 26 integer comparisons for q=3 through 28 were strict. Their
upper values sum to approximately 1016.573701570284 µG, giving
about 0.000015429716 µG below 1016.573717 µG. The smallest margin
occurred at q=22, about 0.0694308777 millionths of a µG. The extra
fee precision alone leaves the other roundings of GroupedPair in
place, so a larger result than the estimate 1016.570548 µG in
TicketChainBound §4 is expected.

The replay used the book order from an earlier branch at
ed99052cad. The current script uses the order on main. For these
inputs the two orders agree by the common maximizer check in
[GroupedPair §6](Uniform2754WorkerThreeGroupedPair2752.md)
with the option `--last`. Both take the reachable isolated key set
in `rear_rows`. No equality of the two orders for arbitrary books
is needed.
