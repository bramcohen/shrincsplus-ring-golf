# Erasing large donors with a bound for each age vector

Use the mixed branch of HeavyHeadColumns. For any fixed family of
large sets, index its large interior sites by the corresponding
Large.Menu arcs. When k named heads choose these sites, enumerate
the heads once. An injection into the donor indices determines the
ordered deletion from the arc set. Its weight is bounded above by
the product of the age-three through age-five cell prices. The
reduced edge has denominator at least one and a physical excess
bound, so this uses only the site location for each donor.

For a fixed remnant R, bound the nonnegative scalar price of each
original set by F(R,g) at the actual ordered vector g of erased ages.
Use Large.completion_bound directly. Its injective code consists of
the erased ages and positions. Summing the positions costs at most
the product of the corresponding 15,31,63 times one unitInterior
per named head. Sum over age vectors and then over R. This works
when the maximum depends on the full multiset of ages. A hypothesis
that pays at every deleted length compatible with the final gap
alone would also demand payment for different age multisets, which
the small exact completion calculation need not supply.

For each original set S, use one Small.Lists family. Cover the
chosen pairs by the images of (S,p), where p is the ordered small
list. Extra representations can only increase the bound. On each
image assume that the non-direct footprint is the disjoint union
of the fixed large interior sites and the small sites indexed by p.
The large positions do not depend on the small list since ages at
most five precede every age at least six. Bound the pair weight
(coefficient, falling price and surcharge) by the family scale
times the product of gap weights. Splitting injections according to
the subset W of heads paying large donors and summing the small
assignments leaves Lists.price at the complementary cardinality
as the scalar price in the previous paragraph.

Let A(k,l) be the sum of the resulting age-vector bounds over the
remnants, including the products of 15,31,63. For h named residual
heads require

    sum_{k=0}^h choose(h,k) A(k,h-k) ≤ H · 26^h.

After multiplication by the product of unitInterior and use of
26 times unitInterior = headInterior, this is the residual payment
of HeavyHeadRanks. No division by a head price occurs, including
when that price vanishes. Only h up to the number of available
sites need be checked.
