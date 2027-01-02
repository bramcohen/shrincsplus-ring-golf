# Lazy HT3 subtree calls

[subtree_seek](../src/HT3LaunchLazyTree2752.lean) covers every nonroot
join, frames 2–411, in the keygen and signer images under fixed HASH.
It runs from a lazy seek until one local pair is returned or a full
frame in the subtree takes the capacity branch.

## State between calls

[RowState](../src/HT3LaunchLazyRowState2752.lean) describes stored
STEP, CUR and the two child lengths independently of the current PC.
A row with room has either a fresh draw with CUR clear or a saved
cursor with the exact counts after a draw. A full row needs no cursor
premise. [Forest](../src/HT3LaunchLazyForest2752.lean) requires that
state at each join below and including the selected frame.

The other inputs are `Loaded`, [Inventory](HT3LaunchLazyLoop2752.md)
for the current lists, and seek PC, frame and zero mode register.
[Outcome](../src/HT3LaunchLazyPath2752.lean) preserves the inventory,
signer marks and all outside frames' counts, record areas and STEP/CUR.
On success it supplies the updated forest and the suspended draw.
On a full branch it gives the actual full frame, its count and the PC
at instruction 159 relative to seek.

## Parent execution

[Solver.parent](../src/HT3LaunchLazyParent2752.lean) uses a solver
for each child. The [bottom services](HT3LaunchLazyAgain2752.md)
supply these directly at frames 103–205. Structural induction supplies
the other levels, including frame 51 with children of different heights.

1. [Descend](../src/HT3LaunchLazyDescent2752.lean) in 18 instructions
   to the child selected by STEP. Its execution preserves the entire
   [opposite subtree](../src/HT3LaunchLazySubtree2752.lean).
2. [Scan](../src/HT3LaunchLazyParentScan2752.lean) the actual eligible
   partners after a child return or from a saved CUR. A hit inserts one
   pair and retains both child states.
3. On exhaustion, [turn](../src/HT3LaunchLazyParentLoop2752.lean) to
   the other child. Every successful child call consumes one free slot
   across the two child lists, so this loop terminates.

## Cost

The HASH count is exactly the increase in the [sum of list lengths](../src/HT3LaunchLazyVolume2752.lean)
over the subtree. Cycles equal instructions plus 147 per HASH.
[The instruction allowance](../src/HT3LaunchLazyAllowance2752.lean)
charges the scan after a descent to the new child slot. The new parent
slot pays for its insertion and any initial saved suffix. A full branch
adds at most one unfinished descent per level.

[Outcome.parents_bound](../src/HT3LaunchLazyParentBound2752.lean)
gives ceilings of 49 HASH blocks, 12,182 instructions and 19,385 cycles
per request on frames 103–205. The general bound depends on remaining
slots in both child subtrees. The root, batch mode and further execution
past the capacity branch remain separate.
