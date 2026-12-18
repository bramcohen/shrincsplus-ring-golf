# Right endpoint and target averaging

This note concerns the split calculation with LAG_RIGHT, LAG_WAIVE and unit target stride. It does not justify an unconditional numerical bound. The [integer audit](Uniform2754ChainRightReview.py) checks 20,480 local child cases and 1,024 deterministic word tests.

## Which slot is served?

Orient as in [Return](../src/Uniform2754ChainRimPostLagReturn.lean), at t = j+1. Write Y for the next ten oriented target bits, most significant first, p for their first c bits interpreted as an integer, and b for the next bit. A selected right endpoint at age c is at 1024+2^c. The target is at 2^c+p. Right endpoints are last in a minimal left-to-right cover since their intervals reach the right edge. The earlier alternate exception for c=9 requires x<2^(8−d), excluding x=512. No earlier center is possible by windowCases.

The marker children are 2^(c+1)−1 and 2^(c+1). Thus p>0 precludes Used at c. For p=0 the local roles are as follows.

| Target bit b | Marker bit | Result at c | Subsequent treatment |
|---|---|---|---|
| 0 | 1 | joins center | continue as a follower |
| 1 | 1 | visits sibling | ordinary departure |
| 1 | 0 | sends to sibling | rank comparison and left half of return interval |
| 0 | 0 | sends to center only | idle and left half of return interval |

In the last two cases the path starts one below the low edge at c+1. After i−c−1 more steps the support is [2^i−2^(i−c−1),2^i) modulo 2049. Thus retaining only the left half in Spectrum is exact, with one fewer free bit. Do not reuse an independent full marker premium on the follower or departure branch. The ordinary departure price must itself handle reentry.

For c>0, pairSite at c uses offsets 1025,1026 for incoming zero and 1024,1023 for incoming one. Solving against 1024−p gives only p=1, outer. This can aid c−1 but excludes the four active roles above. It cannot be the first-zero waiver at c−1 since the incoming bit is one. The no-middle case excludes such a repair. In the mixed relaxation to the first 768 positions, the left edge of this right interval is 1024−2^(9−c) ≥ 768 for c≥1. If it is omitted from the selected cover, keep it eligible for ordinary pair pricing. This argument does not apply to an analysis that selects the full cover in the mixed case.

## Word rank calculation

For slot i in a four-slot word fix the whole target rank word and let m be a set of slots required to be silent. A sibling visit permits exactly i outside m. A send requires the marker rank strictly worse at i if i is in m. A join followed by first departure at j>i requires j outside m and strictly worse ranks throughout m intersected with (i,j). That direction event has mass 2^(i−j). Staying through the word requires the same tests with j=4 and has mass 2^(i−3). These are the two terms remaining in g after subtracting the sibling visit and send. This derivation keeps a single word rank sample. It requires that the selected marker has no previously charged comparison in this word. A preceding comparison at s<j (here j denotes the first failure) would require a center or alternate at distance at most three from the marker, ruled out for pre-only histories by the short-span exclusion in [Prefix](Uniform2754ChainPrefixReview.md). The failure slot itself is relaxed to silence in the word calculation and must not introduce a test for this marker.

## Why the target average is available

For each fixed failure index j≤27, first bound the contribution pointwise for each entire target direction sequence, averaging independent helper directions and rank words. Use a common upper bound B(Y) for all remaining target turns, including all positions of the initial target and both orientations. Only then sum over target tickets. The ten positions j+1 through j+10 are below 46. Flipping any chosen subset using [toggleTurn](../src/Uniform2754ChainRimPostLagFirst.lean) fixes j and the rank data, and translates Y by exactly the chosen XOR mask. Thus each fiber has the same cardinality. More generally the same holds for any weight invariant under these ten toggles. The resulting charge is the arithmetic mean of B over the 1,024 prefixes. Sum over j afterwards. Never condition the target bits on first failure, a selected cover, or the occurrence of a repair.

For a fixed target, subsequent independent fair helper bits match its prescribed directions with the same probabilities used in the word calculation. Any change of tariffs or mask based on Y must stay inside B(Y). This argument requires pointwise continuation bounds, including the terminal envelope, and a uniform ticket sum or invariant exterior weight. The nine-bit StableAfter interface alone does not imply the ten-bit hypothesis. The numerical calculation also needs a separate proof for inserting premium labels into the ordinary transfer without an unjustified discount.

The exterior weights can be checked directly at the [load comparison](../src/Uniform2754ChainRimPostLagLoad.lean). The residual occurrenceCost in Alias29ContactsPartition.lean is an average over buckets and a uniform target ticket, with multiplier Load.unitCap k. The ordered part has the same average by weightedRoutes in Uniform2754OutsideTripleRoutes.lean, applied to the marker indicator, then summing the orientations and assignments. Load.commonPrice depends only on k and the load. In both terms leave every event indicator inside the pointwise comparison. Thus the exterior weight is invariant under all ten flips. The guard can average the final two independent target turns separately since j+10 ≤ 37. This verifies the averaging step for that interface, without asserting the pointwise bound.
