# Substitute ordinary edges in row allocation and group the fee loss

Let the copies i : I, tag, game, atom and leaf family be as in
ReaderSixRows2752. For each i supply one exact matched Copy at
length q−4 for its leaf, with the five conditions used in
ReaderFreeSnapshot2752. The copy type may use any common tag type.
The row function has domain B × ReaderLeaf.DeskKey.

## Allocating the witnesses

For each needed copy without terminal signal use the same
missing subtype as ReaderLeaf.markEdge. Define ordinaryMarkEdge
at key k and word w by k.1 = tag i and the ordinary witness
on the right of ordinary_edge_iff for k.2 and w. Keep
k.2 = (c.entries es,y) in this witness. The allocation over
ordinaryMarkEdge has the original finite target capacity at k.

For each i, k, w use ordinary_edge_iff on that copy to show
ReaderLeaf.markEdge i k w iff ordinaryMarkEdge i k w.
Function extensionality and propositional extensionality give
equality of the two edge functions. Substituting into Allocation
preserves the assignment and the cardinality of each selected set
exactly. The missing subtype and terminal signal stay fixed.

Define visibleCost i as the right side of visible_feeTotal, using
rows k ↦ row (tag i,k). For every i, total_paid followed by
visible_feeTotal gives the empty-target rateSum = visibleCost i.
Unfold pays. Thus rowTest is equivalent to smallRows, the
inequalities cost i ≤ visibleCost i, and
Allocation row ordinaryMarkEdge. This is the full local
six-row interface. In particular a row of zero target capacity
cannot witness the selection of any copy, because that would put
its chosen word in a selected set of cardinality at least one.

## Fee loss with multiplicity

For arbitrary rows, the visibleCost difference between constant
row seven and row is the free-snapshot sum of the losses

    loss k = floorQ - (actionTable2752 (row k)).fee.

The fixed fee terms cancel because the fixed fee set does not
depend on rows. Use row7_fee_eq_floorQ and Finset.sum_sub_distrib
for the free sum. For a finite I and copy weights wt : I → ℚ
define

    occ = univ ×ˢ univ filtered by j ∈ row7FreeSet at i
    key (i,j) = (tag i, snapVisibleKey (walkViews at i,j))
    weight k = Σ (i,j) ∈ occ.filter (key (i,j) = k), wt i.

The weighted sum of the per-copy differences equals

    Σ k ∈ occ.image key, weight k * loss k.

Distribute wt i over the free sum. Rewrite the two indexed sums
as a sum over the product and use the defining filter of occ.
Apply Finset.sum_fiberwise_of_maps_to with codomain occ.image key.
On each fibre rewrite key (i,j) = k from its membership, then
factor loss k outside the inner sum. The theorem holds with
rational weights of either sign. When weights are nonnegative,
including weights obtained by counting the actual grid halves,
the deficit per reached key is nonnegative by table_bounds.

Keep the full free occurrence set even when selected words are
deduplicated. The selected set and the fee multiplicity belong
to different sums. The formula does not supply an upper bound on
missed launch weight or construct an opportunity fee.
