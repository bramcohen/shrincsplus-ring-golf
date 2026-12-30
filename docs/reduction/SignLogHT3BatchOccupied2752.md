# Three words of each occupied HT3 batch record at 2,752

## Approach

Use the trace of the full batch, with the code placement and entry
input. Keep allocation separate from occupancy. At cap five with one
record present, index one already lies outside the occupied prefix.
The last output array alone cannot certify the records dropped by
filtering. Work directly with the count before the filter.

## Estimate

For a layout g, the initial count is g.r. Each matched insertion
adds one block and one 32-byte record. The final count is exactly
g.r plus the number of blocks in the trace and at most g.r + g.cap.
The only record offsets needed are 0, 8 and 16. They are disjoint
from both possible twin marks at offset 24. No distinctness assumption
on the stored labels is needed.

## Proof

The argument specializes the full-join observation in
`bramcohen/astra-w18-boot`, `docs/reduction/SignLogBootOccupied2752.md`.
Use two independent inductions on the same history. The existing
`HT3.Loop.Batch.linked` supplies the origins of the two pointer halves
for each new index. Its disjunction alone does not give preservation
for the old prefix. For that, prove the following stronger invariant
for each protected offset and for the two payload words together.

At count n, each index below g.r still has all three original words.
Each index from g.r through n − 1 holds a payload below 131 times
2^120. Setup writes COMPLETE, strictly before the record array.
Identify the actual setup endpoint by determinism of Steps. On an
ordinary turn replay the code using `turn_replay` and apply the
resulting frame to both 32-bit halves of each aligned word. At
finish the filter writes neither the record array nor a protected
word. Both cases cost zero blocks.

For an insertion, the table gives START and the slot START + 32n.
The pair reply writes a packet outside the old prefix. Its store
fills the next slot, and the scan can change offset 24 in that slot
and in one earlier slot. If 32k + d = 32j + 24 with d one of 0, 8,
16, reduction modulo 32 is impossible. The END update precedes the
array, and the output pointer write follows it. Thus each protected
old word is unchanged. The fresh record has the low 120 bits of
the answer and a digit reduced modulo 131 above them. Its value is
at most (2^120 − 1) + 130 times 2^120. Advance n by one and use
the remaining history. This accounts for exactly the one additional
block in the insertion constructor.

At a new index the old-index alternative of `Batch.linked` is
impossible. Its other alternative identifies the two stored halves
with truncated addresses read from the input row and column arrays.
Both reads are 32-bit quantities, so zero extension recovers the
original pointers. This proves the requested provenance even for an
entry absent from the final filtered array.

## Lean cost

Use the existing link proof and the matched record fields. The
additional proof needs one structural history induction, a fixed
three-offset argument, and arithmetic on the two stored limbs. It
does not enumerate the capacity, the pair grid or hash replies.
