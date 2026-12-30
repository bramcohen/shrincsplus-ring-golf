# Pricing the first contact after an initial run

The earlier record envelope needs one extension. The last contact of a label can be absent even though the label has a released point. For example at width 16, q = 4 and date 11 the live numerator counts 16 hits and the per-label basic price in units of 1/2048 is 16/15. An initial run diverging at turn zero releases at date 1. A reachable endpoint ten turns later has price 2 in those units. No preceding contact is available to supply the difference on a label used for the first time. This is a transition example, without a claim that a particular full path is selected. It rules out deducing the old transition disjunction just from the interval laws.

## Local and Geometry

Keep the earlier record proof as RecordLocal. Permit a second Local constructor. Index the exit credits directly by label l. At the current date s and point z read the main and separate exits as functions of (l,latest l), including the none case for an initial run. For each take max(exitCost−1,0), or zero for no exit. Add the two. This sum is fixed by the prefix since latest agrees for every extension. It can be positive on excluded labels, which only enlarges the upper bound.

Use the actual nine sets of exiting labels with adjusted maximum at most e. Each charged main record at turn t belongs to the set for t/4 when that block is in range. For a reachable exit require lag at least ten or at least nine at the guard. Thus only turn s−11 contributes for ordinary positions. The guard's two possible turns 33 and 34 are in one block and cost at most three per label. A separate exit occurs on at most one label at j+i+1, i ≤ 5 or i ≤ 1 for triples. Since j ≤ 27 its lag at the guard is at least ten. This gives exactly extra + exitUnit by Fresh.allowance, including the width-16 correction. There is no generic exit-budget hypothesis.

For every completion use the fresh off-owner count, capped unit rate or one of the recorded exit costs. The base is max(1,rate) off the excluded set and zero on it. The two surcharges dominate either excess and the common base is at most basic/q by fresh_cap. Subtract one per excluded label up to d, using the clipped difference of the full basic price and d. This is precisely local_budget with allowance above. The numerical comparison is used only on supported dates.

Use sweepRank for all sites, with a distinct finite tag per site. A head's tail precedes it on the same label, with no intermediate contact on that label. The phase and tag order is injective, so latest_eq identifies the predecessor. Applying the preceding construction at each extendible free site gives Geometry. A site with no completion needs no quote.

## From draws to rows

For each positive history use disjoint bit intervals up to 45 and the injective per-block vector labelling. Apply positive_product to the pointwise vector test, turn cover and owner split. Multiply by the nonnegative normalization. Bound the resulting product by the external factor times the monomial and site factors. Use this in ofRecords with the geometry above. Take the external cost of a slice to be common times its model total, without adding any rounding.

For each block take a finite list of alternative types, each providing a finite set of dated strings. Weight an individual string by its actual ordered bill divided by the divisor. Sum first over strings then alternatives. The empty string costs its single coefficient, the compulsory case keeps the mandatory factor outside and the ordinary nonempty case isolates the first date. These bounds give localBound by summing the corresponding row contributions. The pointwise cover and sum of external factors must concern the same coding of the physical draw. Combining them yields TokenRows, then RowsAt on supported traces.

The construction necessarily needs physical data. Family only requires positivity and key validity and w is arbitrary. In particular w identically zero is nonnegative but charges zero even on a trace containing a positive summand. A universal RowsAt from nonnegativity alone would force every such summand to vanish. This is why the physical covers, incidence and separation facts and comparison with the chosen kernel must be established independently. This argument supplies no proof of the 75 pair ceilings.

## External costs without a grouped inequality

Fix a supported trace and an eleven-string code. The external index is a pair consisting of a c-element subset of Fin q and an ordered guard choice. Use all pairs, with c the initial count. Define their draws by filtering the original summands on both the code and that pair. Each positive summand has a valid pair by the start-count and guard tests. The sum over pairs therefore covers the original mass exactly, regardless of how many histories are later needed to bound one draw. Zero summands may have invalid codes.

For every such pair allow the product of (u−1)^(q−c), the individual guard weight and the eleven string weights. The site calculation may use any smaller price by monotonicity of the final price in ofRecords. Summing the rectangular product gives choose(q,c) times (u−1)^(q−c), the sum of guard weights and the same string product. The first factor is precisely initial because a supported trace begins at start c. Apply the guard law to the second and nonnegativity of the remaining factors. This proves external, including for a code containing no positive draws. There is no freely specified external bound or pointwise sum cover in this construction.

## Numerical effect at λ = 257/256

**Increment 0 ticks = 0 µG. The conditional margin remains 6,023,742 ticks = 5.7446880340576171875 µG.** No rebooking is needed for this repair. The gap was in the earlier Local witness, not the numerical model in InteriorHistory2752 §§1–2.

In each block take one set of labels exiting there, including initially labelled and newly arriving tokens. Their union costs at most the count of all exiting tokens, even before using distinctness within a block. Thus the adjusted maximum used for that union is at most the adjusted maximum of blockExits. At date 11 the example uses one of block zero's existing e+2 slots at width 16. At all dates, the combined sum over main exits is bounded by the single existing SiteBill.extra, which is e from date 11, plus two at width 16 on dates 11–14, plus 2e at the guard. There is no second extra for initially labelled tokens. The separate immediate exit still uses just exitUnit. Hence the new site's bill is HistoryTransport.localBase by associativity. Neither changes any matrix entry or ceiling.

Using the same provisional pair ceilings, ceil((2,220,768,243 + 3,752,528) × 257 / 256) = 2,233,210,306. Subtract from 4,271 × 2^19 and divide by 2^20 for the margin above. The missing physical proof must count all block exits and prove the lag conditions. This comparison does not independently certify the pair ceilings.
