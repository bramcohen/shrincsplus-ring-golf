# One capped scan at 2,752

## Approach

Use the actual hash response for the current index. Dispatch the
reply by its pick and by the physical history lookup on a match.

## Estimate

The hash costs one block. Preparation costs 12 ordinary cycles.
The direct tail costs at most 93. On a match the tail costs at
most 91 + 1 + 314 + 7 = 413. Thus the entire scan fits 425.

## Proof

The reply frame preserves the moving bound. A skip increments
the index and tests that bound, including at equality. A marked
skip first restores the destroyed constants. A fresh pick supplies
both the selection equation and the paying machine state. Package
the actual trace as a fixed segment and weaken to the maximum.
