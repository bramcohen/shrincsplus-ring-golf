# Nonroot owner and lower-tree batch loop

`OwnerLoop.full` in `OwnerLoopFull2752.lean` follows one internal
second-pass frame of the signer. The site can be any of the three owner
trees or HT0 through HT2. For seek base `b` and matched index `r`,
the entry is `loc b (r+60)`, the generated `full` label. At the end,
x4 points one 64-byte frame earlier. If that address equals x6, x7 is 2
and execution continues at `loc b (r+79)`, the root combiner. Otherwise
x7 is 1 and execution resumes at seek.

## Input

The same `HT3.Loop.Input g p m s` describes the state before the store
to COMPLETE. It requires a nonroot frame in x4, nonzero x7, the HASH
ports and x27 set to 131, and positive output capacity. START, END,
LEFT, PARENT, OUT, USED, STOP and the parent modulus are read from
memory. The output is empty. The adjacent child frames hold the two
output-list ranges, with readable 32-byte records for every child
pointer. The layout supplies alignment and separation, including
space between START and OUT for all complete records and up to one
fresh record per output slot. The parent modulus must satisfy
`Uniform2752.JoinLabel.Fits`.

These are local caller obligations. The theorem does not establish
that a walk from an arbitrary signer invocation reaches this state.
It stops at the next frame, before any root offer or callback.

## Execution and data

The initial dispatch saves END into COMPLETE. Every equal-label
comparison takes the one-instruction nonroot bypass of the prefix
guard. Lookup searches only the complete prefix and appends the first
slot with both child links equal. A miss executes one HASH using the
same fixed function as every other miss. The insertion records the
answer, child links, label and twin outcome, then appends the new
pointer through `use`. The comparison cursor advances before lookup.

`OwnerLoop.History` records the actual actions, costs and intermediate
states. Earlier pointers retain their order while their twin flags
are refreshed after insertion. `Batch.fresh` gives the fresh pointer
subsequence in allocation order. `Batch.current` ties all pre-filter
flags to final memory, and `Batch.output` gives the stable subsequence
with zero flags. COMPLETE stays fixed. END advances by 32 bytes per
HASH block and USED by four bytes per survivor from the output base.
The register frame preserves x1, x2, x3, x6 and x27, among others.
The tree word at 0x2008 survives every HASH. `Batch.unchanged` covers
aligned 32-bit reads away from the HASH packet, END, COMPLETE, USED,
the record allocation and the output list.

## Child pointers at a comparison

[History.turn_reads](../src/OwnerLoopTurn2752.lean) recovers the
full memory frame of a recorded comparison. The turn may write USED
and the output table. All other aligned words, including the packed
links in the records, stay unchanged. When lookup reaches the matched
site, x17 and x18 contain the entries from the row and column
**before** the right cursor advanced. Both indices are in range.

The action fixes the lookup cost, but a reused record can take six
or seven instructions to append. The proof decodes the first
instruction at each possible continuation. None can move to another
continuation in one instruction. The recorded suffix therefore starts
in the same state as the replayed comparison.

## Child pointers through a full batch

[OwnerLoop.full_linked](../src/OwnerLoopBatchLinks2752.lean) takes
the same input as `full` and returns its usual `Run` and `Batch`
together with [ChildTrace](../src/OwnerLoopChildWords2752.lean).
At the end of the filter, the first `g.r` slots retain their original
child pairs. Every slot appended by a HASH contains a pair of pointers
from the input lists of the two child frames.

The [linked walk](../src/OwnerLoopLinked2752.lean) applies
`History.turn_reads` at the comparison that leads to each fresh
append. The append stores both pointers at offset 16. A twin mark
writes at offset 24 and the two pointer stores are outside the
records. These facts preserve earlier pairs across all later appends.

[Batch.survivor_children](../src/OwnerLoopSurvivor2752.lean)
classifies any printed survivor by its allocation index. For an old
slot, the caller still has to justify the original pair. For a fresh
slot, the caller gets the two in-range child indices and the exact
values read from the input lists.

## Cost

`Run.execute` gives exact resumption for every remaining fuel. For
ordinary cycles `c` and blocks `h`, the instruction count is
`c - 17*h` and the total charged cycles are `c + 130*h`. Each fresh
pair incurs 18 extra ordinary cycles for arithmetic, and the HASH
itself consumes one instruction. The number of blocks is at most the
output capacity. `OwnerLoop.budget` bounds ordinary cycles by

```
setup + (7*complete + 17) * (right_length + 1) * left_length
      + (7*(complete + capacity) + 75) * h + 8*capacity + 10
```

Here setup takes 10 steps on an empty left list and 11 otherwise.
`OwnerLoop.piece` packages the path for paid signer composition.

For a caller tracking one-block HASH instructions directly,
`Run.replay` reconstructs the prefix in any relation closed under
ordinary steps, a valid one-block HASH with that same answer function,
and concatenation. The caller supplies the three constructors.
