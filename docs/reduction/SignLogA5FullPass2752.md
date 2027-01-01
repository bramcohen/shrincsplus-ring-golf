# The signer's two passes from the tree entry

Paper, pending audit. Fix sk, m, h and put L = eval h (leaves sk), T =
triples L. The goal is TopAgreement whenever eval h (root scanFull sk)
is some p. Use [SimClose](SignLogA5SimClose2752.md) with ideal fullPass T.
The simulation bound below is deliberately loose. The independent priced
return supplies the actual cap.

## Before the first tip

Use the installed call prefix and the common builder of
[SeekCalls](SignLogA5SeekCalls2752.md). The call saves x1 = 0x1010 and
x11 = 0 at 0xb2000 and 0xb2008. Returned.saved preserves both. For each
f < 412, HT3Coeff.returned identifies the triple at f. Rewrite idealLeaf
using leaf_eq, then use the length of L and triple_get. This uses the same
builder execution for the prefix and the readback.

Apply liveCall.ports and Frames.run restricted to the signer code. The
packet index is zero. The range [0x2060,0x92000) misses both port writes
and the heap. Thus the triples persist. The control word also misses the
heap, and x3 persists. Read back the installed static fields and use
Rep.init separately on each child of 1. Both cursors start empty, the root
cursor and step are initial, and structural induction on a shape gives
false for its initial twins flag. Retain x28 = addr 823 and output pointers
at all frames. This proves the signer version of retrySeek, with code base
0x5808 and link 0x1010. All steps after the builder so far are ordinary.

## First pass and retry

Apply first_run with liveBlocks and liveCall. For either outcome, x3 and
the link persist by the register frame and ctrl_touch on both child shapes.
A pick already supplies Terminal. For a retry, OUT, USED and STOP of each
frame are untouched by either child and disjoint from frame 1 offset 24.
Read the environment before changing x7, then transfer its fields through
the register change. Transfer both child representations and x28 as well.
Hence at the second seek x4 points to frame 823, x7 is one and all output
pointers are initial. Intersect this simulation with firstPass_indices.

Use the descending invariant of Top2752ScanDown with link 0x1010. At
frame j the snapshot is A = retryHeap x, the current heap is H, frames
2 through j retain their snapshot, frames above j are finished, and frames
1 through j have pending outputs. Keep the environment, saved link and
SmallLR of A. The base at 823 follows from descending_start on the two
representations, empty finished suffix and retry_smallLR. At a tip apply
tip_batch_counted and TipDone.preserved. At a join obtain JoinPre from the
cursor, child lists and bounds, then use join_batch, kept_own for earlier
nodes, kept_frame and kept_high for the finished suffix and pending fields,
and kept_link for the saved word. Completion changes only frame j. Thus
the induction decreases j, with frame 2 transferring to root mode two.
The sum of stepAt over 2 through 823 bounds the simulation.

At the root use the same RootIn as Top2752ScanRootPick. The finished
children supply both list order and slot indices. The prepared comparison
is equivalent to agree on each pair of indices. If no match exists,
pairs_none yields none. Otherwise the row and column exclusions prove
pairs_head with the precise first pair. The two pointers are aligned by the
list bounds and slot stride. Read their slots and use pick_up to identify
the narrowed child values. The restricted batch code therefore yields
Terminal for the mapped rootPick with the signer link preserved.

## Closing the simulation

Bind the descent to the root selection, giving recover. For a direct pick
use zero steps instead. Bind after the first pass with their common upper
bound retrySteps, then append liveCall.finish in at most ten steps. For
both outcomes the PC is 0x1010. In the some case x10 is one, memory and
x17,x18 persist, so reading chosenPair gives the two zero-extended limbs
of the narrowed model pair. This bound is rootBound + retrySteps + 10.
No individual variable-cost simulation was used to extract a path.

Unfold root and evaluate the leaves bind. Its successful result forces the
mapped fullPass value to be some p. Top.root_narrow removes both width
conversions. The ordered calls of fullPass T occur as the suffix after
the leaf calls in root, so root_common covers every one. Apply
agreementFromSim and actualCoverOfAgreement.
