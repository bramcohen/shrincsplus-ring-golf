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
