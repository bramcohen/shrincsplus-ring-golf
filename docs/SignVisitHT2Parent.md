# First HT2 parent at the next seek

[VisitData.to_ht2_parent](../src/SignVisitHT2Parent.lean) starts with
the [live scan and successful selection](SignVisitRoute.md#first-ht2-match).
The first parent adds
68 instructions, 215 cycles and one HASH block. At PC `0x4f2c` the
prefix has used at most 570,417 blocks including the salt. The count
table, the original seed words, all 1,328,199 offers, the chosen tree
and all 512 leaf readbacks are still available.

[Returned.follow_links](../src/SignRouteTipParentRead.lean) reads
the two 32-bit child addresses from the parent record at that seek.
Following the addresses in order gives the four payload words of the
actual parent query. Its header is `0x2200`, its tree number is the
selected row at `0x2008`, and its last two words are zero.

`ParentRead` relates this reconstruction to the eight input words at
`0x2000`, the four reply words at `0x2040` and the reduced parent record.
The next descent and the rest of the lower search remain separate.
