# CERT.3.2.6.C — old HT cost on the projected answer array

Let the widened shape retain each modulus and copy each
old rank to the same side and index of its widened tape.
For a widened flat answer array, there are two ways to
construct the old residue tree. First restrict the flat
array by growTreeSites, group its words by ansTreeEquiv,
and apply resTreeOf. Alternatively group and reduce the
widened array, then apply restrictStageResidues.

The resulting old residue trees are equal. At a leaf
both are unit. At a join the first components agree
pointwise: both read the same widened word by the same
cast on the side index, then apply reduction modulo
max(1,m). The two recursive components agree by induction
on the old shape, taking the restriction of the widened
flat array to the corresponding child as the new input.
This gives the Lean equality stage_residues_project for
arbitrary flat arrays. Specialize it at HT0 to the tree
component of treeOfferEquiv along ht0RankEmbedding.

Define FullOldSquares on an old residue tree by true at
leaves and by sufficient pairs for the full node output
cap in the old square at every join, conjoined with the
same predicate on both children. This event depends only
on the old projected tree words. If the shape is valid
and FullOldSquares holds, every root demand within the
old output cap satisfies OldDemand. The proof is
structural. A leaf needs only the cap assumption. At a
join of width n, the node cap bounds the demand and the
square contains at least that cap. Let s be reach at the
demand. The two list lengths are n and n, so stop_bound
gives s ≤ 2n. Both (s+1)/2 and s/2 are therefore at most
n. Validity equates both child output caps with n and
gives validity of each child. Apply each induction
hypothesis with its respective rounded demand.

Apply WShape_grow_eq_of_old_demand to these two facts.
For HT0 this identifies the widened ideal traversal
cost with the old quoted cost on FullOldSquares, at
every demand within the old offer horizon. Fairness of
the projected bit-word array is already available from
ht0_price_arrays_fair. The count premise is a predicate
on the same old array used by that quote. A physical
cost bound still needs replay of the installed cursor
and callback transitions and an implication from the
chosen shortage cover to FullOldSquares on this array.
