# Selected terminal uniqueness

Fix a place p, layer l, triple t, carry c and leaf i. Two
PaidTerminalNode witnesses with compatible recorded maps have
equal nodes. Compatibility only requires equal values where both
maps are occupied.

Repeat the common-table construction of paid_common. Glue the
first hash on its trace to the second elsewhere. Coverage and
compatibility imply agreement on the intersection, so each trace
has its own hash answers on the glued table. The two ready
states satisfy the same side relation by equality of the tags and
carry. Run togetherPaid on the glued hash and apply replayed_hit
twice. The common result cannot be none. Thus both original end
states realize Won with a single heap G.

For each end state, any two Picked trails at the same place agree
at pair zero. Their last pairs agree by the two operand registers.
Descending induction using trail_pairs_eq gives the assertion.
Consequently their chosen pointers at zero agree.

Apply Won.shared at placeAt l i to obtain one common trail. To
show its chosen pointer is a slot of G, take the first root hit
and move its explicit trail to the first end state by trail_move.
For each link use chosen_slot at j+1 followed by view_words at
offset 16. This is another picked trail there, so its zero pair
agrees with the common trail. Apply chosen_slot at zero and use
row_placeAt to identify the index. Now view_words for the two
views and words_eq for the two root hits give equality at offsets
zero and eight of this slot. The two supplied picked trails have
these same chosen pointers by the zero-pair argument. Apply the
terminal value function to the equal words. The sibling equality
in SameCells alone would not justify this step.

Two witnesses matching a common table are compatible. In particular
the projection chosen by paidHit_terminalNode equals any actual
selected terminal witness for a matching paid run at this tag.
