# Low-load complete first covers

This audit concerns the complete terms of [ResidualCompare](Uniform2754ChainResidualCompare.py) for q = 4…28, widths 16, 32, 64, t = 2…28 and m ≥ 4. It finds no extra mathematical debit from changing to these loads. The result is conditional on the same independent-helper, ordinary block, quota and terminal comparisons as [the high-load calculation](Uniform2754ChainRepairPhysicalBulkTable.md). Numerical enclosures are still needed. The dates with an open gap, sizes below four and all dates outside this range require their own accounting.

## Routing and capacities

* The ordered proposal applies at t = 4…28 and m = 4…10. Dates through 26 use the original grant prefix and 27–28 use the same calculation extended through block seven. Both latter dates land at cut 28 with the ordinary middle word. The [stopped-carrier argument](Uniform2754ChainRepairPhysicalCarrier.md) applies because the near generation j ≤ 8 gives t+j ≤ 36, with no pair imposed across the release. No forced direction multiplier remains in this proposal. The terminal still retains the full outward fee.
* The projected proposal applies to the entire range. It uses q real labels in the moment, injection ratios and final contact test. At t = 27,28 all available cut dates are less than ten steps away, so the projection uses only the necessary leaf contact. The remaining 19 or 18 free direction bits more than suffice. The previous seven-ray saving on prefix omissions is **not** used for these loads.
* At each date and size one may take the smaller proposal for the whole event. The size-eleven row groups all larger covers too. Projected charges carry the ratio 2049/2048, plus the extra cut factor for an interval of ten, before taking that minimum. Both prefix omission budgets are paid outside the minimum.
* A grant uses at most q real labels and one added trajectory. The rolling capacity argument with tier Q = q+1 therefore applies. All integer Wave witness and window checks pass for Q = 4…29. The transfer stores degrees through Q+1 at radix Q+2. The ordered contraction retains total degree at most Q, and the projected census uses only degrees through q. The additional stored degree cannot exclude any actual assignment. The projected route uses the same capacity upper bound even though it needs no added trajectory.

## Eligibility and repeated labels

The [checker](Uniform2754ChainRepairPhysicalLowCheck.py) enumerates each short signed displacement at t = 4…28 through j = 8. In the first word only a centered helper that departed at r < 4 can become a previously centered marker. Its gap at departure is one. The earliest possible generation is seven and the maximum applicable point fee is 2/2048. Thus the first-word switch at m+4 ≥ 13 and the fee 4/2048 suffice. For t > 4 the same x and y thresholds and premiums as the large-load grant pass. The check uses the shortest possible size j+2 for a prescribed generation. Direct enumeration gives maximum generation m−2 for each size 4 through 12. This covers both new ordered sizes nine and ten, and confirms that no ordered row needs repeated owners.

Here is a tightening of the repeated-label explanation in [PhysicalBulk](Uniform2754ChainRepairPhysicalBulk.md). The actual marked-polynomial generator uses

    v = 1024 >> (1 + bitLength(d))

where d is the distance of the later site from the nearer endpoint and bitLength(0)=0. For a contact repeated after a generations the two-site calculation requires generation ten for the second contact, the opposite earlier endpoint as source and d < 2^(a−1). Thus 1 + bitLength(d) ≤ a, so even this tighter v satisfies v/1024 ≥ 2^(−a). The checker tests all 2,046 such contacts against this precise fee. The earlier text's larger fee is unnecessary. An inclusion-minimal cover has at most one earlier source on either edge, as same-edge source intervals are nested. Hence there are at most two repeats. At q ≤ 9 the maximum possible m is q+2 ≤ 11, where generation ten is impossible. This improves the maximum to q. All surplus rows for these q have zero charge before integer rounding. At q ≥ 10 the projected tail includes through q+2 with both possible repeats. Its factor two for the generation-nine exception remains necessary.

## The nominal negative count in the projected prefix

The ordered prefixes already clamp the oldest cohort to the population. The projected prefix uses 28 in the update even for q < 28. Let k, x, y be the exact counts, z the padded oldest count, n = q−k−x−y−z, and ny the number of y labels restricted to the second half. The recurrence may have n < 0. It never uses n as an actual cardinality on these dates. Put

    z' = min(z, q−k−x−y),  n' = n+z−z'.

The count available on both halves is z+y−ny+n = q−k−x−ny. Together with ny this bounds the activated degree r by q−k−x, so the next exact counts sum to at most q. This proves k+x+y ≤ q by induction, including the initial binomial. The real oldest cohort fits z' because its surviving labels are disjoint from the exact groups.

The first possible padded z is at block index three. From then on the untouched point-bit rate p is at most 1/2048, checked by integer arithmetic for all three widths and depths 12…31. Replacing z',n' by z,n in either half-rate sum adds

    (z−z') (1/2048 − p) ≥ 0.

Any excess tagged premium is nonnegative. The number available on both halves is unchanged, so the elementary symmetric bound and the activation-tail allowance only increase. The recent count is saturated at q, and excess premiums can only move a rate upward in the sorted envelope. No later recurrence evaluates a cardinality-indexed table at negative n in the eight-block replay. For formal implementation one can use z',n' and the displayed nonnegative addition to reproduce the same prices without any signed cardinalities. The omission count still fits the 28-slot enumeration because the stored update preserves k+x+y+z ≤ 28. Physical qualifier clipping is unnecessary for q ≤ 28.

## Independent numerical check

Run this with the three work directories of [ResidualCompare](Uniform2754ChainResidualCompare.py), or use the same directory twice for the combined [offline replay](Uniform2754ChainResidualReplay.py).

    python3 -B Uniform2754ChainRepairPhysicalLowCheck.py LOWER UPPER LATE

The checker starts from the prefix rows and uncontracted suffix tables. It independently constructs the marker polynomial from shapes and sums over individual suffix records without packed join code or the coefficient files. For a cell (k,a,b,c,d) and i,j,l marked owners assigned to groups B,C,D, use f = a+b+c−i−j and n = Q−k−m−f. The weight multiplying the prefix entry at (k,f), marker coefficient and cell value is

    (b)ᵢ (c)ⱼ (d)ₗ (n)_{d−l} / 2048^(d−l)

with falling factorials and impossible indices omitted. The load weight is applied once. At q = 4…9 all three widths and every candidate ordered size were tested at 4,5,27,28. At q = 10,19,20,28 both sizes nine and ten were tested at 27,28. All 372 comparisons passed, including 134 zero cases. The maximum relative discrepancy on positive rows was 6.67 × 10⁻¹⁶ or less. This checks the join, indexing and normalization, and leaves the prefix and suffix values themselves to be certified.
