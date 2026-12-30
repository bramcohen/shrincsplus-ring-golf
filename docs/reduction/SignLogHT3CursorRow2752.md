# A priced row for each saved HT3 scan

## Approach

Apply the cursor bound after the clipped-range and draw
instructions. Preserve the original Change relation so existing
insertion and rank arguments apply at the reported endpoint.

## Estimate

The range test uses at most 14 ordinary steps, the draw one
and the partner loop at most 6,000 plus the reserve decrease.
The sum fits 6,015 steps plus the incoming reserve after paying
for the outgoing cursor.

## Proof

If the draw lies beyond the limit, advancement clears CUR.
Otherwise align the input pointer and bound the clipped end.
Use the actual read and write addresses to identify STEP and
CUR with the halves of the written word. Frame two uses equal
residues. Frames three and four use the extra address headroom
at their clipped ends. In either case use the same partner bill.

The advance and match branches each write only the cursor word.
Its address is distinct from both seed words and the log word
for all three frame addresses.
