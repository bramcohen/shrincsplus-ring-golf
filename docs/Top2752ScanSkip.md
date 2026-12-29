# Read-only steps in a recovery grid

[Top2752ScanSkip](../src/Top2752ScanSkip.lean) proves the miss and
row-change cases of the [recovery induction](reduction/KeygenRecovery2752.md#combining-the-usable-pairs).
At PC 324, `CombAt.skip_grid` follows the machine until the next
matching comparison or the end of the grid. The proof uses
[`Next.turns`](../src/TopBatchNextRows.lean) for termination.
It falls by one on each miss and at each row end. With an empty
right output every row takes just its end step.

`GridWalk` records the exact ordinary steps and cycles, unchanged
memory, and registers preserved outside `Next.clob`. Thus `CombAt.keep`
restores the same entries and output at the stopping point.
The model's `pairsFrom` list describes what remains to be processed.

* At PC 351 this list is empty. The last row end uses five steps.
* At PC 324 the two cursor registers point at the first matching
  pair. The list starts with that pair. Its tail starts in the same
  row, one column later. The hit itself has yet to execute.

For active row i and column j, let m and n be the output lengths of
the left and right children. `gridSteps` reserves

    8 ((m − 1 − i)n + (n − j)) + 6 (m − i)

steps. Skipping a miss spends eight and changing rows spends six.
At the filter there is one step to spare. At a hit there are exactly
eight steps plus the allowance for the remaining grid. From the first
cell, `gridSteps_bound` places this term within the
[grid budget](reduction/KeygenFuel2752.md) using the two child
capacities. The entry prologue and the old-pair lookup or insertion
charges are separate.
