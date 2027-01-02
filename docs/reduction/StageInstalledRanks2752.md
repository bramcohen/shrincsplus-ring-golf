# CERT.3.2.6.C — installed rank trees and old-array projection

The corrected arithmetic in StageCouplingSplit2752 counts
genuine indices of expanded trees. Define the two enlarged
trees by increasing the existing capacities at the affected
depths. Keep child orientation, modulus and the tree
structure.

For Owner, increase the root capacity to stageLimit 0. At
depths one, two and three increase capacities to stageCap 0,
2640 and 1250. Use max with the original capacity and zero
as the additional minimum elsewhere. The Owner index is
ShpSite of the resulting tree plus its root offer ranks and
the original Half and Quarter bands. The bands have no
changed depth or capacity.

For HT0, increase the root output width to stageLimit 1.
Increase the child widths at depths one and two to stageCap 1
and 2540. A Shape join stores both its output capacity and
its children's common width, so apply the depth rule at
depth d to the output and at depth d+1 to the child width.
Use max with the original width at each coordinate.
Take the index to be TreeSite of the resulting tree plus
its root offer ranks. HT0 has no first-hash scratch. HT1
and HT2 retain their original shape, offer limits and
leaf-only first-hash scratch.

The inclusion of an old index in the enlarged tree is by
structural recursion. At a non-root site, the path through
the disjoint sums stays identical, while Fin.castLEEmb
embeds the rank into the larger capacity. At the root use
the same operation on offers. Owner's Half and Quarter
coordinates use identity. Finish each inclusion with
Function.Embedding.sumMap, which preserves injectivity even
when different sites use the same rank number.

Use Fair.restrict for the expectation of the resulting
old-array projection on every finite inhabited value space.
It is applicable to the uniform enlarged array after
ordinalCoupleEquiv. No chronological prefix interpretation
of the old coordinates is needed. Rank counts follow from
owner_tree_slots_card or tree_site_card together with the
root and band cardinalities. Expanding the recursive
capacity updates gives exactly the installed totals already
listed in StageCouplingSplit2752.

The actual scheduler must identify each physical request
with the logical site of this tree before applying
ordinalCouple_of_replayed_prefix. The inclusion and fairness
lemmas supply the coordinate types and their joint law,
including the unused tail ranks.
