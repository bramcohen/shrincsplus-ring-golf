# Progress for the chosen paid execution

## Approach

Use the two comparison results at the actual HT2 endpoint. The caller
selects this endpoint and can keep the decoder execution witness in scope.

## Estimate

Use one common budget. The success comparison has reserved one halt
instruction and the failure comparison has reserved the full retry cost.

## Proof

Evaluate the staged visit once. On success its three flags and owner
output transfer through the halt comparison. On failure the reported
stage selects a prefix, and the high-memory retry theorem restores the
invariant for the next live iteration when both counters permit one.
