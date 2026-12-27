# HT3 caller memory through both frame-64 exits

[Launch.signer_route64_workspace](../src/HT3Workspace2752.lean) starts
from the loaded 2,752-byte signer for any key, message and fixed HASH.
It returns the [same execution, costs and marks](HT3RouteMarks2752.md)
together with `CallerState` at PC `0x5a3c`, whether x4 points to frame 256
after a miss or frame 520 after a match.

* `workspace` gives x2 = `0x18d0`, the startup words, history bitmap
  and count table. Each of these memory reads agrees with the loader.
* `pads` and `zero` cover all 36 path padding words.
* `packer` and `clear` show that every word in
  `[0x70000, 0x710e0)` agrees with the initial state and is zero.
  `LeafReturn.packer` aligns the recorded 412-leaf return with the
  loader's actual 31,165,291-instruction prefix.

`Signer64.callerStates` gives the same properties at the first parent,
tip 516, both sides of the comparison and the exit. The
[first right draw](../src/HT3LaunchFirstHeader2752.lean) exposes the
packet and record writes, END at frame 513 and the frame 256 cursor.
[FirstInsertion.callerFrame](../src/HT3WorkspaceFirst.lean) identifies
that cut in the recorded traversal. At the pair, 13 ordinary instructions
precede the next HASH. Comparing the counts just before and after that
instruction forces both cuts to occur at instruction 115.

[Group.Route.callerFrames](../src/HT3WorkspaceGroup.lean) composes the
record, cursor and frame updates through the fourth and fifth seeks,
the fresh group, the comparison and both continuations. The
[frame lemmas](../src/HT3WorkspaceFrame.lean) also cover insertion into
a nonempty table, including both label writes on a twin hit.
`CallerState.move` transports the result across later steps that keep x2
and `CallerFrame`. Traversal beyond these exits remains separate.
