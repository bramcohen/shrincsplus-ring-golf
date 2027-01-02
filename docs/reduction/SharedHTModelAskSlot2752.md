# Recover the packet from a bottom-up model slot

The slot layout identifies a frame, a kind and an ordinal for each
word. Connecting that ordinal to an issued native read also
requires the packet equation for the model slot.

For a single tip, the output slot at ordinal (k) always asks
the first-tip packet at (k). For a double tip, the scratch slot
at (k) asks the first packet. The output slot at (k) asks
the second packet with the scratch word at that same ordinal.
These are the two cases of `doubleTip.ask`; their numeric
indices are (k) and (mathrm{cap}+k).

At a join let (L_T) and (R_T) be the two child slot counts.
The left child slot (k) is at index (k), and the right one
is at (L_T+k). The join's schedule restricts the ambient
words to the corresponding child embedding and invokes that
child's schedule. At its own output slot (k), the join has
index (L_T+R_T+k). Both child-index tests are false. If the
child evaluations succeed with lists (L,R), the schedule
reads element (k) of the alternating discovery list truncated
to the join's installed output capacity, then applies the
join packet constructor. A missing child or missing discovery
produces no packet. The rank bound by capacity alone is not
a witness that the discovery exists.

At the root the two child schedules are concatenated with the
same offset rules. These equations compose along the path to the
frame described by a word block. The model and physical layouts
use the same child offsets and the double-tip scratch order.

In a replay under the completed catalogue, the physical tip
header supplies the installed rank. For a double tip the earlier
read already identified the scratch word, so the second packet
uses the same scratch value on both sides. At a join, the
catalogue frontier identifies the operand pair at the physical
output rank. This is the successful lookup needed in the
model's output-slot equation. Applying the fixed atom encoding
then gives the physical query packet. This last comparison uses
the installed frontier invariant, not just the slot count.
