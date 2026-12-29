# Exact narrow-table contents on the capped signer at 2,752

## Approach

Retain the complete difference row produced by the narrow
loop. The weaker memory frame alone cannot establish allCounts.

## Estimate

Seven setup instructions and 398 iterations of nine instructions
cost 3,589 ordinary cycles. The stronger postcondition costs no
extra instructions.

## Proof

Use the installed windows of SignLogBootNarrow2752 and the loop
invariant of SignNarrow2752. At each index the two source addresses
lie outside the destination row. Preserve the previous differences
and store the new difference at the next cell. At 398, project the
final registers and exact row into Narrow.Done.
