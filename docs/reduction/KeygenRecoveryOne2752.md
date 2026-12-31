# Cost of one recovery combine hit

[Top2752ScanUseOne](../../src/Top2752ScanUseOne.lean) follows a label hit
at PC 324 through exactly one output append. It uses the
[first matching index](KeygenRecoveryLookup2752.md) in the complete prefix
`F`, even if earlier turns have already appended new records.

`CombAt.one_hit` simulates `useB` on the singleton list of matching child
indices. Reuse takes no HASH block. If the lookup misses, the old prefix
fits one capacity and the current entries number at most
`F.length + out.length`. Since the output still has room, a fresh entry
fits in the double-capacity list. The
[counted insertion](../../src/Top2752ScanUseTurn.lean) spends one block
and appends the old length as the output index.

In both paths the entry count increases by the exact block count and
the output length increases by one. The proof preserves the unrelated
memory and registers and exposes either the next column at PC 324 or a
full output at PC 351. `useB_cons_bind` splits off this singleton from
a longer pair list while retaining the same search prefix for the tail.
