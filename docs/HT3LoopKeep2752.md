# Memory preserved by the internal HT3 batch

[Loop.Batch.memory](../src/HT3LoopOutside2752.lean) lifts the
[batch](HT3Loop2752.md) frame to a statement about `getMem` for
any 64-bit key. Given the layout bounds, it preserves every key
outside the following half-open intervals.

| Area | Start | End |
|---|---|---|
| HASH packet and reply | `0x2000` | `0x2060` |
| Active frame | `g.f` | `g.f + 64` |
| Record and output pools | `g.a` | `g.d + 4*g.cap` |

For an aligned doubleword inside machine memory, the proof joins the
two 32-bit reads preserved by `Batch.unchanged`. For an unaligned or
out-of-range key, `Batch.outside` uses the actual trace. The
[checked instructions and HASH writes](../src/SignRouteMemory.lean)
cannot target such a key, even inside one of the listed intervals.

[Loop.Batch.tree](../src/HT3LoopTree2752.lean) additionally preserves
the doubleword at `0x2008` inside the packet. It takes the code
witness, the entry PC at `full` and the original `Loop.Input`.
It applies to any recorded batch on either image.

The [ordinary turn proof](../src/HT3LoopTurn2752.lean) compares each
recorded action with the ordered scan. A reuse action establishes
the same first hit and scan cost. Its append can take six or seven
instructions. No exit instruction can reach another allowed boundary
in a single step. This rules out a one-instruction difference and identifies
the actual endpoint, including its registers and memory. For a new
pair, the packet keeps the tree word and the record, twin marks and
pointer writes lie above it. Setup and filtering also leave it intact.
