# Finished frames during keygen recovery

## Space after each output list

[Top2752ScanFinishedGap](../src/Top2752ScanFinishedGap.lean) proves the
spacing used in [the recovery induction](reduction/KeygenRecovery2752.md#frame-preservation).
The allocator advances twice by four bytes per output slot. The first
advance reaches STOP. The second reaches the next frame's record list.
`next_list_eq` derives the exact address from `Frames.advance`, with the
existing layout bounds ruling out word overflow.

Consequently, for any later frame `j` with `i < j < 824`,
`out_before_lists` gives

```
outAt i + 8 * capacity i ≤ (lists j).toNat
```

This leaves room for an aligned eight-byte access to the last four-byte
pointer even when the current frame has an odd number of slots.

## What a parent can read

[FinishedFrame](../src/Top2752ScanFinished.lean) relates a machine
state to one processed heap entry. It distinguishes three quantities.

* The full list length counts every stored record. A tip has five
  slots. A join has room for twice its capacity.
* COMPLETE identifies the end of the prefix before fresh insertions.
  The prefix fits both the frame capacity and the full list. It has
  length five at a tip.
* The filtered output list may be shorter. [Kid](../src/Top2752ScanUseLay.lean)
  relates OUT and USED to the heap's `use` list. The pointers occur in
  that order, and each index lies within the full list.

At boundary `j`, `FinishedFrames` requires this relation for each
`i` with `j < i < 824`. It starts empty at 823. `FinishedFrames.advance`
adds the newly processed frame assuming that the other heap entries,
their headers and memory above the current output array stay unchanged.
The gap above puts every later slot in that protected region.
`FinishedFrame.keep` also checks the aligned load containing each
packed 32-bit pointer.

## Completing a tip

[TipDone.finished](../src/Top2752ScanFinishedTip.lean) advances this
boundary at every tip from 823 through 412. It uses the memory guarantee
in `TipDone` for the previously processed frames. For the current frame
it additionally requires COMPLETE and OUT. The coarse memory guarantee
excludes the words containing these two fields because finishing a tip
writes COMPLETE and USED. [The tip finish](../src/TopBatchTips2752.lean)
exposes COMPLETE and preserves the low half next to USED via
`FinishedTip.words`.

The implication allows all five records to be filtered out. Constructing
the step simulation with both extra fields and composing the descending
steps are separate obligations.
