# Common first positions in a middle-date book

This supplies the indexing part of 3.3.2 for HeavyHeadPickLot and HeavySlotOffsets on `bramcohen/astra-w20-heavy` at `aa5d12e5ad2777f3b95c7c49684725282de264ec`. Fix a finite choice set C of pairs (xs,ys), a first date j, and a common first frame. Assume the role and frame pins exist at each pick, that the large lists satisfy Enumerated and that each small member satisfies inside. The desired fields are Picks.Lot, Uniform.fixed_eq and Representative.other for the resulting indices. Uniform.length and Uniform.zero still need separate inputs.

## Finite indices

For each distinct xs in the first projection of C include a large index (xs,i) for each i < xs.length. For each b = (xs,ys) in C include a small index (b,h) for each h < ys.length. Use disjoint tags. Add ordinary sites as a finite set of full Site values with rooted roles different from first, and add guards and arrivals separately by ordinal with unrooted roles.

For b in C send the two summands of Pick xs ys to their corresponding indices. Define footprint b as the image. Equality of two images forces equality of tags and of the ordinal within the tag. This proves injectivity, and surjectivity onto the footprint follows by construction. Use the empty footprint off C. Let J be the large tag and read its arc by xs.get i. Thus left, right and arc in Fits hold by projection. Intersection with J is the whole large list of indices for xs, independently of ys. This gives fixed_eq even when the same xs admits several companion lists. Tagging large indices by b would fail this equation for two such pairs with nonempty xs.

## One deduction function

Order the large indices for each xs by (age,i) and the small indices for each b by (age,h). Use the zero-based sorted position as D for each large index. Use xs.length plus the small sorted position for each small index. Put D = 0 on ordinary sites and guards and use the incoming count plus sorted local ordinal on arrivals.

Use `Small.pickAge` in `Uniform2752LargeFirstLabels.lean`, lines 12–14. On `.inl i` it returns `(xs.get i).1.val`, below six by the Fin 6 arc coordinate. On `.inr h` it returns `6 + (ys.get h).1.val`, at least six. Thus a small pick never precedes a large one in age. Both groups have role date j+1+age. Therefore concatenating the two sorted orders gives a nondecreasing sequence of dates. Each order contains each index exactly once, so the concatenation defines a rank equivalence onto Fin (Fintype.card (Pick xs ys)). Its values agree with D, including on shared large indices. This gives FirstRank and finishes Lot using the assumed pins. The largest deduction on a nonempty footprint is its size minus one, so deduct there follows if its size is at most q+1.

If an eligible A member outside the footprint is Ordinary, its root excludes both the first tag and the unrooted tags. It belongs to the ordinary summand and hence has zero deduction. Equality with another site then forces that same summand and equality of its subtype values. This gives other and ordinary uniqueness. To use this construction one must still realize the pins, prove the support bounds and check coefficient and port assignments on the deduplicated ordinary sites.

## From a representative to the other rows

The rank calculation takes place on one representative. Given the remaining fields of `Representative` and the same history's row data, use `Run.all_ranked` in HeavySlotRepresentative2752.lean, lines 69–76. It copies frontRank and other unchanged. For align it uses `common_path` from HeavySlotPath2752.lean at site 44. For frames it rewrites by `common_frame`. The common path agrees on sites through 44 and directions strictly before 44. The companion [ordinary construction](HeavyOrdinaryPins2752.md) names the corresponding transfer lemmas for menus. No equality of the physical samples is needed.
