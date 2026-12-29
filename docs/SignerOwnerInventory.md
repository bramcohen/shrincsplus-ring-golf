# First-pass owner frames in the 2,752-byte signer

Import [SignOwnerHeapVisit](../src/SignOwnerHeapVisit.lean) and open
`Alias29.U2752.Signer.Scan.Stores.Owner.Heap`. The lemmas use the actual
owner sites at heights four, five and six, with any fixed HASH function.
They supply the list and frame facts for [first-pass dispatch](SignerOwnerLazy.md).

## From installation to a child return

`start` takes `Owner.Installed` and `Menu.AtSeek`, both available in
`Attached.Route.Search`. It gives `Active` with zero list lengths and
`Waiting` at STEP zero for every inner frame.

* [Bounds](../src/SignOwnerHeapBounds.lean) recovers START, END, LIMIT,
  alignment, parent, child or owner, and the zero STEP/CUR word at every
  active index. The [divisor proof](../src/SignOwnerHeapDivisors.lean)
  tracks `x15` through the allocation loop, including noninitial nodes
  in a row.
* [Inventory](../src/SignOwnerInventory.lean) indexes each frame by its
  current record count `c j`. `Active` adds the base, root, mode and HASH
  registers. A scan preserves all counts. Appending to frame `j` gives
  `bump c j 1`. [Update](../src/SignOwnerHeapTurn.lean) preserves STEP/CUR
  at every other frame.
* `Waiting s c j n` means STEP is `n`, CUR is zero, the drawing child
  has `n/2` records and the peer has `(n+1)/2`. `Waiting.resume` uses an
  actual child update to justify the record loads and parent link. A row
  of misses exchanges the children and establishes `Waiting` for `n+1`.

## A bottom-row visit

`Waiting.visit` starts at seek for an open inner parent with a fresh
cursor, a leaf as the drawing child and valid `Menu.Parameters`. It
uses the [seek steps](../src/SignOwnerHeapSeek.lean) and performs the
full-list test on the child. Let `T` be `Lazy.tests j`.

| Case | Executed path |
|---|---|
| Child full | `T + 16` ordinary steps to word offset 150, END equal to LIMIT, memory unchanged |
| Child open | `T + 18` ordinary steps to the [menu](../src/SignOwnerHeapMenu.lean), then the menu, then `16 + r` ordinary steps to the scan outcome |

`Visit.path` gives the menu's compression allowance of 1, 25 or 49
blocks and `r ≤ 4*((n+1)/2)+5`. The ordinary menu cost remains
existential in `MenuMiss.Path`. `Visit.walk` and `Visit.inputs` retain
the walk state and owner inputs, including both salt words.

For a nonroot parent `Visit.finish` takes the scan through either
exhaustion or a matched insertion. A hit after `i` misses has `r = 4*i+9`.
The [matched table](../src/SignOwnerHeapAppend.lean) follows from the
frame and room for one record. The [pair insertion](../src/SignOwnerHeapInsert.lean)
executes one HASH, including the twin scan and END update. With `m`
previous records its ordinary cycle count `o` satisfies `o ≤ 7*m+65`,
with `o = 64` for an empty list. `OwnerLoop.Run` accounts for `o-17`
instructions and `o+130` cycles with any continuation fuel. Execution
returns to offset 18 with the saved next partner, ready for a later
`Active.restart` or a full-list test.

The local transitions leave the traversal order across deeper subtrees,
root matches, and the continuation beyond a full handler to the caller.
They do not establish a complete run from the third visit to the right
full handler.
