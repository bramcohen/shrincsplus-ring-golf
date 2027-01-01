# Keygen recovery through the tip frames

[Top2752ScanTipWalk](../src/Top2752ScanTipWalk.lean) proves the tip
prefix of the [recovery plan](reduction/KeygenRecovery2752.md). It starts
from [RetryAt](../src/Top2752ScanRetry.lean) at frame 823. It does not
assume the machine has reached this state from keygen entry.

## Program and charge

`batchDown_tips` splits `batchDown T (n + 410) H` into `tipWalk T n H`
followed by `batchDown T 410`. The split is an equality of oracle
programs. At n = 412 it places the sweep inside `recover`, with the
original heap and the original order of queries.

`RetryAt.tips` simulates those 412 frames from 823 through 412 for every
sequence of answers. For snapshot A the exact compression count is

    ∑ i ∈ [412,824), (5 − |(A i).es|).

Each missing nonce adds one entry and costs one block. A tip with five
entries adds none. The sweep costs at most 2,060 blocks and 412 × 645 =
265,740 steps. Its cycle bound is 130 times the actual block count plus
four times the step allowance.

## Boundary at frame 411

`RecoverAt` retains the link, HASH environment, mode 1 at seek,
unprocessed output headers, [pending frames and complete
prefixes](../src/Top2752ScanFlatten.lean), and [finished frame
layouts](Top2752ScanFinished.md). The tip sweep also preserves x28 as
the address of frame 823. Later joins can reuse x28.

[RecoverAt.join](../src/Top2752ScanJoinEntry.lean) splits both child
lists at their complete lengths. The resulting `HeldW` keeps every
stored entry, while `CursorB` uses only the complete prefixes. The
`runB_children` equality identifies the resulting program with the
`moreB` call in `batchNode`.

The sweep stops before executing frame 411. The parent index bounds,
the join simulation and the root exits are separate parts of the
recovery proof.
