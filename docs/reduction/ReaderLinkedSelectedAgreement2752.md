# The chosen terminal node is independent of the cylinder witness

Take two successful paid runs for the same layer, tree, incoming
triple and carry. Assume that their partial examined word maps
agree on overlap. This includes any two successful records that
match one installed ordinary table. The corresponding selected
terminal nodes are equal at each fixed leaf. The proof compares
the chosen pointer, independently of the opposite-tip vector.

## The two preserved words at the chosen slot

In SignLogHeapOppTip2752 take r₁ and r₂ on the same logical heap
H, with their corresponding View states. The existing proof of
opp uses the pointer pairs pairsOf at r₁ and moves their trail to
both views. Preserve this explicit pair function in a stronger
result. In addition to the existing facts apply chosen_slot at
depth zero, which is valid by zero_le. This yields the exact
heap slot for the chosen leaf. Apply view_words at that slot
on both sides, and use words_eq at the two realizations of H.
Both chosen payload words are equal after transport to the views.
The original opp follows by projecting its two trails and the
opposite words from the stronger result.

Use this at Won's two root views. The selected path Picked on
each return has the same explicit pairs. For any other Picked
witness of one of those returns, its bottom pair agrees with
this pair. The roots agree because they read the same registers.
Follow the chosen link down from depth to zero using
trail_pairs_eq. This uses only pair equality at each depth;
it does not require any sibling-value hypothesis. Thus the
chosen value is the same for the original Picked witnesses.

## Obtain one heap from compatible cylinders

Factor the part of paid_common that identifies the matching
successful query maps and the common logical heap. It uses the
actual startsPaid witnesses, glue on overlap, togetherPaid
and replayed_hit on both sides. The two successful returns
are the Won views of the same common heap, with their original
returned machine states, because replayed_hit identifies those
states. This part of paid_common does not use showsOpp.
Recover the original paid_common by using showsOpp_unique on
the two Won views. Use the chosen-word comparison above for
the two PaidTerminalNode witnesses, then apply the same
BitVec.ofNat 129 to their equal chosen values.

Consequently the chosen target in paidLeafNode agrees with any
successful physical witness whose first map is compatible with
the recorded map at that same cylinder. Connecting the installed
retained run to that cylinder still needs its exact block address,
incoming carry, charged trace and local table agreement. The
uniqueness lemma supplies the endpoint comparison after those
identifications, without equating different members' raw states.
