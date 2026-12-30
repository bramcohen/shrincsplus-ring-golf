# Reconstructing the four draw requests

Retain the target word at each HeadTrail.targetState when moving
the prior to the callback. HeadTrail.target_newCT computes it from
the same first sibling label used in the quotient field. Moving
a prior preserves ring, call0, call1, call2 and all these labels.
Each divisor is positive and below 65536, so the remainder survives
conversion to a 64-bit word.

For any callback state s let pair(s) be the two 128-bit nodes formed
by concatenating the high and low words at x17 and x18 in that order.
If the leaf and packed position words are those of the accepted layout,
then the offer query equals DrawEntry.request a l (pair(s)).
Word zero has tag 4+256*l below 4096 and leaf below 4096 shifted
by 12, so the OR is addition. The counter and both 129th bits vanish.
Word one shifts the packed position by 9,19,28,37 respectively.
Words two to five are exactly the two pairs of halves, and all
later words are zero. This calculation applies to both callbacks.

At the owner offer, Front.ring.coords, ring.fields, AtSeek.fields
and Held.left preserve the two address words. AtSeek.saved and
Held.left preserve the target from z. Apply Done.selected_draw to
the retained hit, rewrite by the packet equation, and project Covers
from Screened. This proves existence of the layer-0 decoded draw
with its exact carry and coverage for pair(s).

For each upper offer use Completed.selected_iff and drawn_iff
in place of Done.selected_draw. Its inputs are the selected
callback transition and the two address and one target reads.
At every layer the missing link to a path handoff is equality of
the ordered pair of nodes with this memory pair. No injectivity
of the answer function is used.
