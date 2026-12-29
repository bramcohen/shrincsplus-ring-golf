# Slot bound through the HT3 root at 2,752

## Approach

Apply the slot bound to the last two internal batches. Use the
actual filtered length on entry to the root scan. Retain the
selected pair of indices and the successful machine return,
including its register equations, on any nonzero result.

## Estimate

Each batch uses at most 1,101,857,280 steps, with at most 7,183
blocks. The root scan takes at most 412,807,025 ordinary steps.
The intervening closed seek takes at most 25 steps. Including
17 ordinary cycles per block, the two batches, seek and scan
cost at most 2,616,765,832 ordinary cycles. This estimate begins
with a closed parent at the right batch.

## Proof

Use the child bounds on both factors in the comparison count.
For the old-record surcharge substitute the list capacity.
The miss returns zero. A successful selection gives the full
Accepted relation in addition to the ordinary Exit record.
Compose the two batches at the endpoint of the intervening seek.
