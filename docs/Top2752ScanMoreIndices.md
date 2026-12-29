# Index bounds for recovery join completion

[Top2752ScanMoreIndices](../src/Top2752ScanMoreIndices.lean) covers
the index invariant at the [wide completion loop](reduction/KeygenRecovery2752.md#joins-411-down-to-2).

`CursorB.indices` handles the empty queue and the filtered queue at
a live cursor. Each surviving pair is in range for the two complete
child prefixes and satisfies the join's agreement test. Fresh draws
use the same fact about `newP`. For every possible HASH reply,
`askB_indices` gives back exactly the queried pair.

`moreB_indices` proves that the result consists of the old entries
followed by a list of such valid pairs. It handles zero fuel, a full
parent, exhaustion, a fresh draw and popping the next queued pair.
`MoreIndices.extend` transports the bounds and agreement to the full
child lists, which can be longer than their complete prefixes.

For the machine boundary, `runB_smallLR fuel hi held cur small`
requires the upper bound on the join index, `HeldW`, `CursorB` and
`SmallLR` for the old parent entries. Use it with `SimRun.inv` to keep
the prefix and the two 32-bit index bounds for the whole result on
every oracle branch. The proof leaves execution and block accounting
to the wide loop and stops before the usable-pair combine.
