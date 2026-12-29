# First-pass index bounds on retry

[Top2752ScanIndices.lean](../src/Top2752ScanIndices.lean) proves the
index invariant required at the start of
[recovery](reduction/KeygenRecovery2752.md). The proof uses
[`PathInv`](../src/Alias29Sim.lean), so each query may receive any
answer, including a different answer to a repeated query.

At every join, `Indexed` requires each entry's `(li, ri)` and each
queued pair to index the two current child lists. It also records
that the two inputs agree at that join. These are the
[`PairOk`](../src/Top2752ScanValid.lean) conditions. Each node's
entry list stays within its cap.

- `fillP_indices` shows that the returned child lists extend their
  original lists by appending. A failed draw can still change a
  descendant. The prefix property keeps old index pairs valid in
  that case too.
- `nextP_indices` uses these prefixes to retain existing pairs. A new
  entry takes the head of the queue, whose indices survive every HASH
  answer.
- `firstPass_indices` supplies the invariant for the retry subtrees and
  the root queue. `firstPass_with_indices` adds it to an existing
  simulation with the same cost and step bounds.

`retry_smallLR` applies to the snapshot made by
[`flatten`](../src/Top2752Recovery.lean) at the start of retry.
All child list lengths are below 2³². Thus the natural indices fit in
the 32-bit fields used by [`SmallLR`](../src/Top2752ScanUseLay.lean).
The result covers all frames of that snapshot. Later recovery draws
that append entries need their own preservation proof.
