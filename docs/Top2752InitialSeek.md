# Keygen setup before the first seek

[Top2752InitialSeek.lean](../src/Top2752InitialSeek.lean) proves the ordinary
steps after the leaf routine returns in the 2,752-byte keygen image. The
segment stops at `TopCombine.loc 0x1148 141` (0x137c), before the first tip.

| Segment | Entry | Exit | Cycle bound |
|---|---|---|---:|
| [TopCall.Code.ports](../src/TopCall2752.lean) | 0x1158 | 0x117c | 9 |
| [HT3.Frames.keygen](../src/HT3Frames2752.lean) | 0x117c | 0x137c | 60,915 |

`keygen_initial_seek` assumes the return PC, the saved link 0x1020 at
0xb2000, index zero at 0xb2008 and the triples of `ls` in all 412 leaf
slots. It establishes [`seekAt`](../src/Top2752ScanFirst.lean) with empty
subtrees, zero cursor and the saved link. The packet writes and frame
installation preserve the leaf slots.

The stronger predicate `initialSeek` also records x28 = `addr 823` and
the following initial contents of all frames 1 through 823. The two
halves of the dword at offset 48 both matter for retry.

| Field | Byte offset | Value |
|---|---:|---|
| OUT | 48 | `outAt i` |
| USED | 52 | `outAt i` |
| STOP | 56 | `outAt i + 4 * HT3.Frames.capacity i` |

`leaves_seek` assumes a `SimRun` on `Top.leaves sk` with at most
29,215,287 steps and exactly 380,723 blocks and 87,035,316 cycles on
each return. Appending the setup adds at most 60,924 steps and cycles
and no blocks. This gives `mL = 29,276,211` and `BL = 380,723`.

The [leaf plan](reduction/KeygenLeaves2752.md#from-the-last-export-to-seek)
and the [fuel account](reduction/KeygenFuel2752.md) charge all 87,096,240
cycles to `XL`. The exact block count lets `leaves_seek` use
`XL = 37,602,250` in the tie's cycle inequality, since
`130 × 380,723 + 37,602,250 = 87,096,240`.

The branchwise leaf simulation remains a premise. Carrying the retry
fields through the first pass and proving recovery are separate steps.
