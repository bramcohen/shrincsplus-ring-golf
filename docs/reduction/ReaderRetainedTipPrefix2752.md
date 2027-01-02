# Identify the retained tip at the exact successful result prefix

The selected result PC is inside the lower-call run. Equality of
this PC alone does not identify two intermediate states. Compare
the two prefixes from the same physical entry, and keep the
result-free remainder of each call.

## Preserve both prefixes from the entry

StageReturn currently stores the request, frame, completion,
bank and archive. Add the prefix of the lower call from its
entry s to its selected result t, stopping under the same
stop l used by treeRun. The two producers already hold it:
lowerBodyFromReport has runP from ProductAt, and
Payment.Search.actualStage has Search.path. Use their existential
prefix witnesses directly. No new machine execution is needed.

In paid_covers_with_tip keep the prefix from the entry o as
well as the existing full prefix. It is preBuild through
preSetup through preRun. Also return the existing Attached.Inputs,
result PC and one flag at that same chosen state z.
The next carry and paid terminal witness are unchanged.

## Equality at the selected result

For two prefixes with lengths m,n from a common entry to result
states a,b at resultPC l, suppose both have Attached.Inputs
and one. Applying cut_avoids_result at a gives a suffix of j steps
to a successful endpoint and proves that each positive
suffix prefix of length at most j avoids resultPC l. If n > m+j,
the completed prefix of m+j steps is already stopped, while the
second prefix at n records exactly n executed steps. This is a
contradiction by finish and the second prefix applied to zero.
If m < n ≤ m+j, take the result-free suffix prefix of length n−m.
Concatenating it to the first prefix yields length n. By
prefix_unique its endpoint equals b, which is at resultPC l,
again a contradiction. Therefore n ≤ m. Use the other cut
for the opposite inequality, then prefix_unique for equal lengths.

At the retained callback take StageReturn from KeptHead.stageAt.
SelectedUpper supplies the result PC and one flag by its Back.
Build Attached.Inputs for the existing Picked path: move the
request's Saved fields with the existing keep frame and callback
base, and transport the cursor in the safe word 0x1908.
This uses the same Picked.inputs step as build_inputs_of_won.
The earlier argument now identifies the retained callback with z
when the paid cover's entry is Retained.lowerStart.

## Chosen leaf words

In the common result state compare the two Picked paths by
picked_zero_pair. This fixes the depth-zero chosen pointer.
KeptHead.fromTriples then gives the leaf node's low 128 bits
as packCell at exactly that pointer. Both packed 64-bit words
are the ones in the paid terminal witness. LeafAnswer.bound
gives a zero high bit, so leaf_node_of_low identifies the
full 129-bit selected node. It is the paidNodeAt target
after the same block's success and table-match equations.
