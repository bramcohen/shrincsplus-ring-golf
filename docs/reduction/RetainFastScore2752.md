# The grouped score at 2,752

For each Setup take the grouped expansion at all six transitions and
run the radix sweep on the resulting weighted targets. The charge is
the original initial term plus the value of the seventh batch at the
computed terminal tariff. Every transition is exact before rounding by
the [merged expansion](RetainMerged2752.md), so the forward inequality
applies directly. The argument does not require equality between the
rounded batches of two different implementations.

Use the [three ticket functions](RetainTables2752.md) and the six-row
ledger to reconstruct both terminal prices. It suffices to bound the
three natural scores and check the single [joint integer comparison](RetainWalkBudget2752.md).
The grouping makes no change to that comparison. The load range
guarantees q at most 28, and each width is at most 64. The measured
counts for the grouping are recorded in RetainPackedRows2752.
