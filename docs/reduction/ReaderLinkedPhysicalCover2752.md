# Retain the physical chosen tip in paid_covers

Use the assumptions and exact installed entry of paid_covers.
There is one successful run in its proof, with compatible
record r and opposite vector o on the local block, and it is
the run already used to determine the physical next carry.
It also supplies the terminal-node witness at the physical
leaf without a new retained search.

In the successful branch use build_inputs_of_won, as in
paid_covers, to obtain Picked x.p l pairs z at the actual
returned state before PathWindow.cut. Let i be the leaf with
row x.p l = i.val. Won.shared against itself supplies a
picked path for placeAt l i in the same z. Its bottom pair
equals the one from x.p. To see this, substitute equality of
the rows, hence of their depths. Both root pointers are the
same two registers, so trail_pairs_eq carries the equality
down to the bottom. The test at depth zero therefore reads the
same chosen pointer and its two words.

Keep the existing launch, physical setup, successful run,
scope, record equality and showsOpp witnesses. Together with
the picked path at placeAt this gives PaidTerminalNode for
BitVec.ofNat 129 of the chosen value read at x.p. The terminal
comparison from ReaderLinkedSelectedAgreement2752 now maps
that witness to paidNodeAt_of_record at the same block table.

Return also the original physical prefix from u through
preEntry, preBuild, preSetup and preRun to z, and Picked on
the exact x.p path in z. The same prefix followed by treeCut
proves the existing readTarget result. Preserve the current
paid_covers statement by projecting the next carry from the
strengthened result.

If the installed retained-read proof identifies its tip's
low two words with this chosen pointer, leaf_node_of_low
gives equality of the complete terminal node. That specific
retained-read equality and routing the actual installed
entry and whole-block agreement into paid_covers remain to
be wired by the link-cover consumer.
