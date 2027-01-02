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

## Old-priced arrays after projecting the enlarged ranks

For Owner, take the old projection of an installed word array
and split the disjoint sum ExpandedOwnerSite into three
function arrays. Reassociate with the independent embedding
spare so that the OwnerSite array and the spare form one
input, leaving the Half and Quarter arrays as the other
input. The two sum-arrow equivalences and the tuple
reassociation are bijections. Apply fair_embedOwnerTape to
the first input and the identity to the two bands. By
Fair.comp and Fair.prod this is exactly uniform on
Calls.Expanded Node Ans w. This argument uses the original
old shape for the embedding and can keep the enlarged array
separately for the installed failure tests.

For HT0, the old projection is an array on
TreeSite ht0 ⊕ Fin ht0.out. Split the sum and apply
ansTreeEquiv to the tree array. The result is exactly
uniform on AnsTree ht0 times the old offer array, by the
same equivalence and composition laws.

At HT1 and HT2, install TreeSite sh, LeafScratchSite sh and
the offer ranks as three disjoint factors. Embed the old
output-and-offer index by keeping the TreeSite component and
skipping the scratch summand when including offers. Restrict
with Fair.restrict and apply the same tree/offer equivalence.
This gives the exact uniform marginal for the price, with
no extra residue-density exponent for first-hash scratch.
The statement is about the full coupled arrays. The ordered
traversal bound must dominate the restricted good-success
integrand before the integrand is averaged.
