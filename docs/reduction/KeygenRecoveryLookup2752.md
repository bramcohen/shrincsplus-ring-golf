# Keygen recovery lookup on a label hit

[Top2752ScanUseLookup](../../src/Top2752ScanUseLookup.lean) implements item 3 of
[Combining the usable pairs](KeygenRecovery2752.md#combining-the-usable-pairs)
for a join at frame `2 ≤ P < 412`.

The current entries `es` can grow during the combine loop. The search limit
remains the end of the original prefix `F`. For every index below this limit,
`CombAt.query_findIdx` identifies the two pointer comparisons in the query
state with the test of `li` and `ri` in `F`. It uses the saved child pointers,
the 32-bit bounds in `CombAt`, and the prefix equality. If several entries
match, the skipped earlier slots establish that the machine uses the first.

From a live label hit at PC 324, `CombAt.hit_lookup` exposes the head of
`pairsFrom` and follows at most `7 * F.length + 16` ordinary instructions.

* If `findIdx?` returns `none`, the machine reaches PC 240 with the same
  memory, the child pointers in x17 and x18 and the right cursor advanced.
  These are the inputs for [fresh_turn](../../src/Top2752ScanUseTurn.lean)
  once room for a fresh entry is established.
* If it returns `some l`, the two output stores append the pointer for
  index `l`. The proof recovers `CombAt` with the extended output and the
  same entries. The machine resumes at PC 324 or exits to PC 351 when full.

The two equalities are the premises of
[useB_new and useB_reuse](../../src/Top2752ScanUseModel.lean). The result
covers one lookup. The loop induction still has to carry the remaining
pair count and bound fresh insertions.
