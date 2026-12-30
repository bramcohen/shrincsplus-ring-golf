# Capped resume and retry at 2,752

## Approach

Split the code at 0x11cc at the helper call. Keep the post-handler
counters as the source of the next absolute index and failure count.
At the join, require the restored invariant only when the guard passes.

## Estimate

The two pieces of resume use four and seventeen instructions,
plus five inside the helper. Including the four from the slot check
and seven for restore gives 37. Payment 15 stops after three.

## Proof

The first three loads preserve memory and leave the absolute counter
in x25. The jump saves 0x11dc in x3. The helper replaces x26, then
the suffix reinstalls the header and the constant registers without
changing either counter register. Apply the unsigned guard to the two
values. The active branch needs a ready witness. The other branch
needs only the rejection PC. When all slots have been spent, the
three-step test reaches that same PC without reading the scan counter.
