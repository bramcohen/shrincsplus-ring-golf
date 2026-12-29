# Retry at the last HT3 frame

[Top2752ScanRetry](../src/Top2752ScanRetry.lean) proves the register
and frame retention needed at the start of [keygen recovery](reduction/KeygenFuel2752.md#retry).
It leaves the existing [first pass](../src/Top2752ScanFirst.lean)
and its callers unchanged.

## Entry and outcomes

`retrySeek ls s` adds two facts to `seekAt ls s`. Register x28 points
to frame 823. In every frame from 1 through 823, `OutputStart` describes
the initial output fields installed by [Frames.common](../src/HT3FrameInstall2752.lean).

| Byte offset | Field | Initial value |
| --- | --- | --- |
| 48 | OUT | `outAt i` |
| 52 | USED | `outAt i` |
| 56 | STOP | `outAt i + 4 * capacity i` |

`first_retry_field` applies [first_run](../src/Top2752ScanRoot.lean)
directly, so the entry facts and the execution refer to the same initial
state. For a picked pair, `retryPass` reduces to `passAt` and the existing
`picked_field` applies. For a retry it gives `RetryAt` at instruction 141
of the keygen body, with x4 and x28 both pointing to frame 823 and x7
equal to one.

`RootOut.retryAt` separates the words at offsets 48 and 56 from all
first-pass writes. It recovers their values before the mode change and
carries the mode-independent [environment](../src/Top2752ScanTips.lean)
through that change. The saved return, both subtree representations,
the twin indicator and the output fields all hold in the retry state.

## First recovery step

[RetryAt.tip](../src/Top2752ScanRetryTip.lean) takes a heap and its
`Node` witness at frame 823. It simulates `batchNode` within 645 steps
and supplies `TipDone` at the next seek, frame 822. The processed frame
may update USED. For any tip from 412 through 823, `TipDone.preserved`
keeps the saved return, x28 and the three output fields in every earlier
frame.

The first pass still uses `rootBound`. This result supplies no tighter
fuel estimate. Reaching `retrySeek`, constructing the heap from the two
representations and completing the descent are separate steps.
