# Direct first-use insertions

This argument is for the nonnegative word transfer with LAG_COMPENSATE and LAG_TAG. It covers first uses represented by a direct arrival. A helper used solely for a repair needs a separate price. In particular the derivative of the direct count cannot by itself pay for an outer pair.

## Release at first use

Fix a target direction tape, an ordered cover, its assigned labels, and the positive prefix disclosures ending at the last required site of each label. Expose each marker at its prescribed date, leaving later bits unexposed. For any selected label that is still unused after that date, list its *required* next site, if any. Charge this site without prohibiting earlier incidental hits. More precisely, partition physical histories by the first required hit before erasing any negative tests, apply the comparison to the positive transcript for each part, and sum those transcript bounds. Do not condition the forward rate on having avoided the earlier sites.

With a free suffix of length l and a specified destination, there are at most ceil(2^l/2049) direction strings. For l≥11 this gives at most 1/2048. For l<11 split the single possible hit into a baseline of 1/2048 and an extra (2^(11−l)−1)/2048 on reachable slots only. A prescribed outgoing turn costs another half in both terms. The label's remaining turns after that hit are ordinary independent turns. An explicit endpoint split may already expose one turn, shortening l by one. Never charge a second first-use increment to the same label.

## Removing the discount for named labels

Fix k incoming centers, h arrivals and m distinct named increments in one word, with k+h≤q. These are positive assignments, not samples conditioned on silence. Require different labels at different arrivals. The remaining d=h−m ordinary assignments can be priced in their original order. In [SharpCap](../src/Uniform2754OutsideTripleSharpCap.lean) at ordinary index i there are at most q−k−i available labels even if all named exclusions are dropped. Earlier named arrivals only reduce this count. Use the ordinary row inequality on its actual available set, then enlarge the bound to q−k−i. This needs the same uniform ordinary excess bound for every permitted transcript. A named assignment uses its individual price with no occupancy discount.

Thus the ordinary discount is D(k,d) = ∏ over 0≤i<d of (1−(k+i)/(4q)). The tabulated row used D(k,h). Multiplying by

    D(k,d)/D(k,h) = ∏ over 1≤i≤m of 4q/(4q−k−h+i)

restores the required price. The age inequality may keep all h slots by enlarging each named slot's normalized baseline from q to q+z for the nonnegative lag charge z. Keep all departures in the lag histories, including the named ones. Do not also grant them another scarcity saving.

## Multiplicity

Each of the m ordered, distinct labels can choose a different arrival position. There are (h)ₘ injections. The row denominator h! then leaves exactly d!. Each selected increment replaces a factor q/4096 by p/4096 for a specified direction of excess p, so its relative weight is p/q. Only ordinary slots keep the common factor u/(u−1). For a fixed positive monomial with slot counts aᵢ and first named slot i, the specified injections are a subset of the aᵢ(h−1)ₘ₋₁ injections with just that first slot specified. This is the once-tagged coefficient divided by h and multiplied by (h)ₘ. The untagged bound is (h)ₘ. Maximize the tagged coefficient over eligible slots pointwise before summing monomials, or after gathering all nonnegative coefficients at a fixed state and order when bounding a *fixed* requested slot. The latter is valid when the slot is fixed by the derivative index. It is invalid for a slot chosen separately by each realization after seeing the word.

For a label with several eligible slots in one word, differentiating the sum of their variables with equal increment is the sum of slot derivatives. If the once-tagged restriction is used, tag the **union of eligible slots** or sum their contributions. A maximum of single-slot derivatives does not generally bound that sum. A singleton support theorem, or a proof that one slot is prescribed before summing words, is necessary to use a single maximum. The remaining m−1 labels can use the unrestricted derivative. This is the key support check for the current script.

[Integer checks](Uniform2754ChainInsertionReview.py) cover every legal (q,k,h,m) through q=28 and 193,185 small tagged multiplicities. They do not check the site support or the upstream ordinary row assumptions.

## Correction to the tagged calculation

The [support audit](Uniform2754ChainSlotSupport.py) found multiple eligible slots in the same four-age window. With c=0, x=0 and Y=512, age nine support [−256,256) modulo 2049 includes the alternate at 1793. Age ten support [−512,512) includes 511. Their premiums are 3 and 1. For j=2 both ages share one word. The 1,057,792 (Y,c,x) cases include 306,762 pairs within three positions. These include alignments outside the retained cover and are not a frequency estimate.

With the first requested slot fixed, sum its bounded contribution over every possible slot for that label. Each uses at most the tagged maximum and its own premium. Thus use the sum of premiums. The remaining labels can use this same conservative sum although an unrestricted derivative would suffice with a maximum. Older tagged maximum prices are diagnostic only.

Use the Right derivative panels with LAG_PREFER=1, LAG_RIGHT=1, LAG_TAG=1, LAG_WAIVE=1, LAG_LEDGER_CAP=2, LAG_END=2, LAG_COMPENSATE=1, LAG_PRECISE=1 and LAG_BETAS=0,.75,.875,1. Recompute Spectrum in an empty directory with LAG_SUM=1 at unit stride. The original replay used the identical sum branch by forcing method zero internally before the environment option was added. Exclude the zero control. No Jensen reduction in this comparison.
