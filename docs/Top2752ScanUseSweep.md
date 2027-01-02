# The capped join walk during recovery

[Top2752ScanUseSweep](../src/Top2752ScanUseSweep.lean) joins the
[read-only grid walk](Top2752ScanSkip.md) to [one matching pair](reduction/KeygenRecoveryOne2752.md).
It proves a simulation of the `useB` call in
[`batchNode`](../src/Top2752Recovery.lean) from the entry split
through PC 351. Filtering starts there.

`CombAt.use_empty` handles the empty left list at PC 351 in zero steps.
`CombAt.use_start` handles a nonempty left list at PC 324. Its
induction `CombAt.use_grid` counts down the remaining output slots.

* A run of mismatches or row changes leaves the lists and memory
  unchanged. If no pair remains, `useB` returns the current lists.
* At a match the remaining pair list has the current pair at its head.
  Taking a positive number of pairs keeps that head. The machine
  reuses an entry in the frozen prefix or appends one new record.
  Both cases append exactly one output pointer. Filling the last slot
  leaves an empty take, even if more pairs match.
* While there is room, both cursors and the new `CombAt` permit
  another step. This uses the current records for the next comparison.

For child capacities L and R and parent capacity c, the nonempty
case uses at most

    (8R + 6)L + c(7c + 16 + 14c + 58)

steps from PC 324. The first term pays for the grid. Only a hit
draws on the second term. Each fresh insertion adds one block, so
`GridDone.growth` gives the exact block count as the increase in
record length. `GridDone.paid` bounds it by the increase in output
length. The `Fair`, register and memory guarantees hold for every
answer branch.
