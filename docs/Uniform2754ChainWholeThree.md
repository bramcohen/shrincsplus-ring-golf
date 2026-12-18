# Whole-event routing for the three-role price

The active price covers [shape j 3](../src/Uniform2754OrdinarySplit.lean) at q=4…28 for each width and j=1…27. By [deepSplit](../src/Uniform2754OrdinaryHistorySplitThree.lean) the remaining event stays with the other complete sizes and incomplete covers. A route is fixed by the public indices alone. Different witnesses of one event cannot select different calculations. No event combines a discounted mixed price with a direct price.

## First two dates

In the depth-11 coordinates of [the frame](../src/Alias29ContactsFrontier.lean), any three-interval minimal cover requires the middle marker at generation one, x=1. Here is a short proof. The left endpoint interval is [0,a), the right one [2048−b,2048), with a,b powers of two no greater than 1024. They have a gap because the middle interval is indispensable. Its length is therefore at least 512. A nonendpoint marker has length at most 1024. Length 512 could only occur for endpoint lengths 512 and 1024 in either order. Then it would need to start at 512 or 1024, whereas a length-512 nonendpoint interval starts at an odd multiple of 256. Thus its length is 1024, fixing its generation and coordinate. The [enumerator](Uniform2754ChainWholeThree.py) also checks all three possible interval chains directly.

For t=j+1 ≤ 3 set B=width × 2^t ≤ 512. The failed sibling site s lies in [0,B), and a helper site y one further step down lies in [0,2B). No reduction modulo 2049 has occurred. The [oriented displacement](../src/Alias29Geometry.lean) is y−2s or 2s−y+1. Both lie between −1022 and 1023. Neither can equal 1025 modulo 2049, as the middle marker requires. This proves all 150 initial cells empty, including the 25 previously implicit width-16 cells at j=1.

## Remaining dates

* At j in {19,23,25,26,27} keep the original 375 direct charges. Those use the plain grant and the [cubic check](Uniform2754ChainCompactWindowLedgerFiveCubic.md).
* At the other 20 dates use the [new direct transfer](Uniform2754ChainDirectFix.md) on 1,500 whole cells. The old ordinary prices and their early-post assumptions no longer enter these comparisons.
* Keep 2 μG for the additional prefix pruning, plus all three previous nonnegative reserve lines. No savings from deleting any potentially redundant reserve are included. Round each of the new 1,500 prices up to 2⁻²⁰ μG for the forecast. This last rounding is for accounting and cannot turn a floating estimate into a proof.

[All 2,025 rows](Uniform2754ChainWholeThree.csv) give the original and replacement before these reserves and rounding. The remaining proof must validate the partial-word substitution, the two ordinary rank populations, the inner test, quota and rolling transfer, and numerical certification. The auxiliary [mask-restricted route](Uniform2754ChainPostCarrier.md) is unused. No 128/127 multiplier is needed for an unrestricted replay.
