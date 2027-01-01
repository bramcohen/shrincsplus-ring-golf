# HT3 recovery under the expanded reserve

## Approach and estimate

Use the exact step charges of Top2752ScanLoopW and
Top2752ScanLoopEntry at a symbolic join. Keep the oracle program,
frame invariant and recorded block count unchanged. For capacity c
and two child capacities d the complete phase fits

    (c + 2d + 1) (200 + 8d + 7c) + 100.

Over joins 2 through 411 this gives 1612866068 steps. The list
phase at joinSteps2 minus its old completeSteps contributes
2579422484. With first pass 2027799506, root 412807026, tips
412·645, a conservative 147·180000 extra cycles in the walk and
89047476 before seek, the estimate is 6748668300 ordinary cycles.
This fits the 7299987591 allowance in [Reserve](LogCapReserve2752.md).
The first pass and list phase need their own cycle proofs.

## Two phase induction

Let L be the sum of the two complete child lengths. Define
U = 200 + 4L + 7c. For remaining abstract fuel f the seek
claim has fU + 100 steps, the partner claim (f+1)U.
A seek either exits or spends at most 100 and transfers to the
partner claim at fuel f−1. The latter inspects at most L partners
because the draw number is less than L. Its empty branch uses at
most 20 + 4L and transfers to seek at unchanged fuel, leaving
the 100 needed there. A match costs at most 20 + 4L plus
43 + 7c + 8 plus 15 on resumption. Deduct one U and continue at
the previous partner claim on fuel f−1. A full exit takes four.
An initial cursor thus needs at most (f+1)U + 100, including
its 15 steps. Substitute f = c+L and L ≤ 2d.

Every straight section has equal steps and cycles. On the unique
query branch pair_any gives 43+k steps and 190+k cycles with
one block. Thus addition preserves cycles = steps + 147·blocks
throughout, including an initially live cursor.

## Proof cost

Specialize the loop induction at symbolic P and K. Keep the
same scan, partner, insert and frame preservation lemmas.
Prove the two products at successive fuels by ring and use
linear arithmetic for each simulation weakening. Only specialize
the sum after bounding the child lengths by capacities.

## The list phase

Use the turns induction in Top2752ScanUseTight. The total is
11 + 8d(d+1) + (21c+74)c + 8c + 10, including filter and entry.
The exact cycle invariant holds on all straight branches because
each step there costs one cycle. On a fresh turn pair_idx returns
the same 43+k and 190+k relation as pair_any. Reuse consumes no
block. The fresh turn appends one output pointer and consumes one
block. Inductively the block count is at most the output length
increase. As in Top2752ScanJoinTight, the prefix and the list
phase together cost at most 2c blocks. Keep the complete frame
postcondition and Completed in the combined proof. Use separate
modules for the turns and join inductions with the capacity
argument confined to the latter.

## First pass and tips

The exact cycle equality also propagates through fill_run and
visit_priced in Top2752ScanFill and Top2752ScanNext. Keep Credit
unchanged, with steps bounded by fuelV and blocks by fuelQ. At a
tip the successful charge splits as (6,6,0), (62,209,1), (k,k,0)
in steps, cycles and blocks. On an internal insertion the triple
is (43+k,190+k,1). Each has cycle excess 147 times its block
count. All other branches have no excess. Lift the invariant
through IdleClaim by fuel induction and through PricedVisit
by shape induction. At the root use the same fill before the
six-step decision. The root bound of 2027799506 and the 59570
block bound are unchanged.

The recovery tips may keep their existing Fair bounds. This
adds at most 3·412·645 = 797220 cycles to the estimate above.
The first pass and recovery hash totals are at most
59570 + 2·(59570 − 412·5) + 412·5 = 176650. These bounds
are independent of the heap contents. Keep the remaining step
allowance symbolic in both inductions and use addition of exact
costs at each SimRun.bind.

## From the simulation to a priced return

Close the simulation on the suffix image at its own fuel with a
pure continuation. Every accepted endpoint is at 0x1010, where
the suffix has no instruction. Thus the continuation takes either
zero fuel or one failed fetch. The actual suffix execution has
that endpoint and no more than the simulated block count and
simulated cycles plus one. This bound is within the enlarged
ordinary reserve even counting all hash cycles a second time.

Induct on fuel to lift such an execution to a FixedSegment on the
full image. Use the predicate that the final PC equals 0x1010.
At zero fuel or a missing instruction the result predicate
already holds at the current state. The same is true of any
fault or halt. For an ordinary step, its fetch lifts by code
inclusion and its cycle debit adds to the recursive charge.
For a valid hash, use the same answer on both images, add the
block count and weaken the ordinary bound by the hash cycles.
The induction uses natural fuel without specializing it at any
large number. The bound from signer_seek then adds unchanged.

## Summing and composing the walk

Group joins by the pair (target, child) of Uniform2752.Top.row.
The consecutive half-open intervals start at 2, 4, 8, 16, 32,
64, 103, 128, 206, 256 and end at 412. For the tips use a
single interval from 412 to 824. Sum the allowance pair of
steps and blocks, obtaining 4192554292 and 117080. At each
prefix of n frames use a uniform extra 1935n on top of the
step and block charges. The tip case follows from 645 steps
and Fair since 3·645 = 1935. The join case uses exact cycles.
The sum step rewrites just the last term of each prefix. Attach
this bound to the same State descent by binding one node to
the induction hypothesis. Preserve the unchanged heap index
and memory facts on both branches.

The first fill takes at most rootBound including the last six
steps and 59570 blocks. On a hit the tail takes at most ten
steps. On a retry use the descent followed by at most 412807026
ordinary steps. Combining even the larger branch leaves a total
walk bound including a possible final failed fetch of

    2027799506 + 4192554292 + 412807026 + 1935·822
      + 147·176650 + 1 = 6660718945.

All multipliers in the composition are constants. Keep the
frame sums opaque until the final inequality, and sum each
range once with an arbitrary function of both prices.

## Interface

BootProof.walk_price uses the actual matched and call code
certificates of SignerLog.image and stops at 0x1010. Prepending
signer_seek gives tree_price at 557373 blocks and 6749766421
ordinary cycles. Weaken to common_price at 609051 and 7299987591.
The expanded BootProof.paths_of_price can take that price with
postcondition PC = 0x1010. For Reserve.Witness use packed_metered,
which uses the same price and the first return argument. Neither
implication needs an execution annotation by WalkPrice.Bill.
