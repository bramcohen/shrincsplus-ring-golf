# Use the chosen tip for the terminal linked-leaf test

Correction to the node projection in ReaderLinkedLeafRecordSource2752:
the Opp vector cannot be read at the same index to obtain the
selected terminal node. Lower.label in SignLowerPath takes
Lower.sibling at depth zero. For a pair with left value 11 and
right value 17, the opposite value at the left leaf is 17 and
the selected terminal value is 11. The first-query record is
independent of this error.

Fix the same Step.tag, matching paid cylinder and block table.
From a witness of paidHit obtain the successful FinishRun with
its returned state z. FinishRun.result supplies Won on that
state. At any leaf j, placeAt selects a place of that row and
Won.shared against itself gives the selected pointer pairs at
z. The value of the chosen depth-zero pointer is

    let ptr := Lower.chosen (lower l) j.val 0 pairs
    BitVec.ofNat 129 (Lower.value (z.getMem ptr) (z.getMem (ptr + 8))).

This is the selected side of the pair. Define a terminal witness
to retain the same successful paid record, the picked path at
the specified leaf, and this value. Existence follows directly
from Won.shared. On a matching successful cylinder choose one
such witness. A disabled or frozen block still has no target,
and an out-of-range leaf still has no target.

Cylinders.common identifies the partial examined map and
opposite vector with those of the cylinder used for firstAt.
The actual selected-node comparison requires one further
machine equality: the chosen pointer's low two words in the
successful cylinder agree with the retained selected tip's
low two words in the installed run. The low-word bridge is
Retained.tipOfTriple and LeafAnswer.bound. Apply
leaf_node_of_low once the selected path and hash agreement
identify the two witnesses. No assertion of witness independence
is needed to define the terminal target or use the conditional
count. The witness comparison is needed for the actual cover.
