# List and frame interfaces for HT3 recovery at 2,752

The proofs follow [the heap return argument](SignLogHT3HeapReturn2752.md).
All declarations below are in `Alias29.U2752.Top.HeapReturn`.

## List invariants

* [Suffix](../../src/HT3HeapSuffix.lean) proves `suffix_tail` for
  strictly increasing keys. The cursor moves to the accepted key plus
  one. For reuse, `row_step` consumes one column and reduces remaining
  capacity only on agreement. `row_end` and `row_start` include empty
  rows. No distinctness is imposed on the usable indices.
* [Lookup](../../src/HT3HeapLookup.lean) splits the frozen list into a
  failed prefix and the remainder. `frozen_hit` returns the prefix
  length regardless of later matches. `frozen_miss` ignores the entire
  extension. `lookup_project` permits a test on the stored link fields.
* [Filter](../../src/HT3HeapFilter.lean) represents consecutive cells by
  `Segment`. Use `compact_from` with the already filtered prefix as
  `out`. The write index can equal the read index because the load
  precedes the write. `lone_iff_clear` uses index validity to exclude
  a zero count. A physical store must still preserve other cells.
* [RecoveryLists](../../src/HT3HeapRecoveryLists.lean) specializes
  these statements to the model via `draw_tail`, `pair_rows`,
  `frozen_pair` and `compact_output`. The first three modules use
  only the standard library.

## Projections

For [Rules.project](../../src/HT3HeapProjection.lean), instantiate R
with the conjunction of representation and index validity. Take P to
record the local facts needed at one frame. In the join rule supply
both child representations and both index bounds on **every** entry.
The result is `Aligned P` on that subtree.

[Partition](../../src/HT3HeapPartition.lean) proves sibling separation
and root coverage by parent division. In
[Flatten](../../src/HT3HeapFlatten.lean), `untouched` applies outside
a subtree. For `readback`, the final heap need agree with the flattening
only inside that subtree. Thus `frames` applies the two projections to
the same heap, with the left writes preserved across the right writes.
At each index from 2 to 823 the resulting `Frame` carries P, the initial
completion and output fields, the tip fields when applicable, and
the join indices relative to the two actual child lists.

## Cost

Each list proof recurs on a symbolic prefix, suffix or list. The
partition proof decreases the frame index, and the subtree proof
decreases arbitrary shape fuel under the bound 412 ≤ j · 2^f.
The two applications at fuel nine use only the endpoint inequalities.
No proof expands all 822 frames or evaluates a machine path.
