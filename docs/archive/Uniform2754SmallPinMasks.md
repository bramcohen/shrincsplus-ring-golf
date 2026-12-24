# Which later positions can share an earlier label?

The following tests are necessary conditions. A permitted position still needs a valid history. No probability or saving follows just from passing the test.

Use a common target coordinate p in [1024,2048) at depth ten relative to the first frame at t. Fix an earlier left marker (c,b) of age c ≤ 8, b < 2^c. A later marker (z,y) starts at j > t and ends at E = j+1+z. Here 0 ≤ y ≤ 2^z.

## E = t+10

SmallPinExactMask.exactMask forces b = 0. Put M = 2^z, H = 2^(8−c) and q = floor(p/(2M)).

* For H ≤ M require 2048−4M ≤ p < 2048−2M and y < H.
* For H > M require p ≥ 2048−2H. Exclude the case q = (1024−H)/M + 1 with y = 0.

SmallPinBands gives both directions for the arithmetic test. Run python3 Uniform2754SmallPinLagTen.py to reproduce the CSV for all 81 age pairs. Its counts are over integers, with no assumption of a uniform probability law.

## E = t+11+d

Let S = 2^d. SmallPinStrip.intoStrip requires the later coordinate modulo 2049 to lie in the half-open interval S times [(2b−1)2^(9−c),(2b+1)2^(9−c)). Keep the same p across all labels.

* For a scheduled use, test 1024+Sp+w for 0 ≤ w ≤ S.
* For a marker starting δ = j−t steps later, 1 ≤ δ ≤ 10 and z ≤ 14, SmallPinDyadicStrip.dyadicStrip gives the specific coordinate 1024 + 2^z (q xor 1) + m. Here q = floor(p/2^(10−δ)), and m is y for odd q and 2^z−y for even q.
* For δ ≥ 11 and z ≤ 14, SmallPinAfterStrip.afterStrip gives 1024+Sp+w with 0 ≤ w ≤ S. One offset works for all earlier hits sharing this later marker and target.
* SmallPinSharedStrip.sharedStrip provides the weaker common interval 1−2^(z+1) ≤ w ≤ S−1+2^(z+1) without the age cap.

These statements screen impossible histories. The integration still needs the weighted cost for surviving histories including simultaneous later uses and mixed cases, with no duplicate charges.

## A single history for every candidate depth

For t ≥ j+2, fix the name assignment, all scheduled times, the marker list and a cap h ≥ t+10. SmallPinSharedCut.sharedCut gives two integers per label, both defined before choosing depth c or digit b.

1. R is the largest index 1 through 10 with a scheduled time t+R−11 (when nonnegative), or with j+12=t+R for a named label. Take zero if no such index exists. SmallPinStaticRank.rankCount bounds the number of labels at each positive R by one plus three when j+12=t+R.
2. The endpoint is the earliest of h, the first scheduled event strictly after t and the first endpoint of a marker starting strictly after t. If it precedes h it is off center. The free interval ends there, including when a marker endpoint precedes every scheduled time.

For a hit at depth c the earlier span equals 9 at R=c+2, 10 at R=c+1 and 11 for smaller R. Larger R is impossible except at R=c+3, which forces the far named label and j+9=t+c. Its span is 8. The free interval begins at t+1+c minus that span. These statements require live schedules, the named pins, the earlier anchor restriction, valid later marks and j ≤ 27. They allow optimizing one choice per label after summing over depths.

SmallPinRankPrice.rankPrice checks the aggregation for any two nonnegative charges on limited groups. Pay the default adjusted price once per remaining label, add positive differences at each rank times its capacity and add the two charges times their count limits. It requires the individual adjusted bounds and group counts. For a separate far-label premium one can first subtract that premium from its one eligible term, then apply this bound to the remaining costs.

## From individual positions to the local estimate

The checked proof chain uses one remaining label and depth at a time.

* BlockMass groups digits without duplication. The recurrence Narrow.spaced maximizes continuation value subject to the spacing constraint. RowTotal integrates the one-label calculation over all buckets, using a bound of one if the interval is too short.
* PhysicalDepth uses the free interval above. For t ≥ 10, t+10 ≤ h ≤ 44, the suffix length is the smaller of eleven and the distance from the middle site to the first endpoint. LabelBound sums prices over all nine depths with the same rank and endpoint.
* RankScreen removes impossible depths and restricts the extra depth to the far label. ScreenedLocal turns a numerical inequality on the remaining labels and a proof of any additional position restrictions into the LocalSum used by the scan.
* Append shows that working through the list of already selected labels preserves the endpoints of all untouched labels. This is why the same position tests can be used recursively.

The remaining numerical inequality still depends on the child prices, the available labels and their earlier and later events. It is a premise of ScreenedLocal. The proof of the recurrence alone does not certify the numerical pilots.

## Integrated checks

Trail.sitePrice in SmallPinSitePrice turns a finite sum of siteBill values into the recursive LocalSum. Each bill uses all the necessary tests for later markers. It independently tests the earliest scheduled use, even if a marker has already shortened the free interval. One shared target coordinate serves the whole sum. The current proof needs a cap at most 44 and at least t+10. PilotExact checks the equality between the rational position bound and the integer spacing and denominator used by the numerical model.

SmallPinFront.firstMarkEnd proves that for one label with a uniquely earliest future marker, its endpoint is the minimum of that marker's end and the scheduled cutoff. Later markers still impose constraints on positions. The identity permits forgetting them only when computing the endpoint.

## Production variant

SmallPinThinScan.py generates an alternative single Lean module. In that module Trail.sitePrice requires only pinGeometry. The endpoint cap can be t+9, so at t=35 the final physical site at 44 is admissible. A scheduled return still cannot occur before t+10. This variant and the component proof files declare the same names, so select a single route for the final import graph. It has passed an isolated Lean check. The numerical workload, blind-label discount and later-event hypotheses still require integration.

## From individual labels to a block bound

SiteTable.activated uses the 256 table. SiteTable.ordinary uses both the 256 and 384 tables and separately charges the weighted right branch. Each result requires the numerical tables, the geometry and support premises, the window bounds and a valid continuation credit.

SmallPinSiteGroups.groupTable supplies either table from individual label bounds. Each step uses a nonnegative base times an upper bound on remaining labels, excesses for earlier ranks and a sum of nonnegative group prices times capacities. Groups may overlap. Each individual bill must be bounded by its rank allowance plus the prices of groups containing that label. Every capacity needs a proof for the actual remaining set. These results specify the arithmetic still to certify and spend no forecast margin.

## Reuse across histories

Census.table and Census.filteredTable use a fixed map from labels to groups. The recursive table may use the remaining count of each group, the latest jump and the debit. Removing a label decrements just its group. For the filtered calculation, labels in a group must have the same waiver. Both the current allowance and the allowance after removal are computed from the counts.

No exchangeability is assumed. A group price must cover every original label in that group when its count is positive. Each bill still uses the physical rank, endpoint and position mask of that label. A separate bound on stopping costs must hold for every history with the given counts. Only the recursive price lookup is independent of the full history. The proofs allow a finer partition where a common maximum would be expensive.

## A second price for labels with no later constraints

SmallPinScanFree.scanFree works at every time in SiteData when the label is blind, has no later booking or marker ending at or beyond t+10, and every supported assignment serves the target. The right branch additionally requires the label to be unbooked. It charges the reciprocal of two to the power of the free prefix length. The proof uses the actual earlier rank, including the exceptional named label when j+9=t+c.

Trail.conditional retains this bound after earlier selections of other labels. Trail.economy takes the smaller of the ordinary position bound and the sum of these prices for an eligible label. Census.cheapTable joins that choice to the changing allowance and count table. discountInvoice uses the corresponding minimum on the right branch. The numerical generator must supply eligible sets with proofs and retain the full price elsewhere.

## Terminal position tests

For an interval of target coordinates [lo,hi), set width to 2^(43−t−c). For each possible displacement v, let w be the residue of lo+v−width×(1024+b) modulo 2049. A necessary condition is w < width or w+hi−lo > 2049. The strict inequality matters at the wrap boundary.

EndFrame obtains the interval from the same depth-ten coordinate as the other tests, including times 34 and 35 where the terminal level is shallower. SiteData.splitNeeded supplies Census.gatedTable with two separate tests. A label known to touch the terminal pair while lying outside it uses the twelve offsets in [511,514], [1023,1026] and [1535,1538]. A label on the pair uses −1, 0 or 1. Unclassified labels retain the full price. The supporting histories still need to establish those classifications. ChainCompactWindowAuditTail.cpp compares the noncentral test against the exploratory calculation.

## Right branch

At age 10 the four shortest possible spans are all 9. The fifth is 10. The former order 9, 10, 9, 9, 9 understates some partial sums. Prior.rightPrefix bounds any allowed subset by the corrected prefix, including the distinct age-9 and age-11 cases. Prior.extraPrefix proves that the positive excess over the ordinary price decreases with span, for all right lengths 8 through 11 and nonnegative new continuation prices.

Prior.rightGroups charges a base plus positive excesses on subsets. Ramp.rightCap applies it to the right branch of discountInvoice. It is sufficient to prove the subset sizes and each label inequality on activeRight. Every other label contributes at most zero. The corrected later-return column in the pilot is both_sorted_right.
