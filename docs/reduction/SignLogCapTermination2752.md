# Termination from capped signer segments at 2,752

## Approach

Apply the moving-limit argument in
`bramcohen/greimela-73-census`, `Uniform2754WorkerThreeLogTermination2752.md`
and the instruction proposal in `Uniform2754WorkerThreeLogCap2752.md`.
Keep the hash fixed and arbitrary across every segment. Separate the
local machine obligations from the accounting proof.

## Estimate

The accompanying arithmetic check `Uniform2754WorkerThreeLogTermination2752.py`
gives 139,844,304 blocks and 48,837,822,880 ordinary cycles. At 130 cycles
per block the total is 67,017,582,400, leaving 1,701,894,336 cycles.
These ceilings are conditional on the local machine bounds.

## Proof

At scan index i and failed payment count j, activity requires j < 15
and i + 2²¹ j < 2²⁵. For each component of the price plan put S equal
to its scan cost, A to its paid cost and F to its final allowance.
The inactive budget is F. The active budget is

    S (2²⁵ − i − 2²¹ j) + A + (14 − j) (A − 2²¹ S) + F.

Subtract one scan from this budget. The remainder covers either
successor at i+1, including the charge A if j increments. For a still
active paid successor, the scan room shrinks by an extra 2²¹ and
the last factor loses one copy of A − 2²¹ S. These sum to A. On an
overshoot the only remaining cost is F. Induct on 2²⁵ − i and bind
each segment to the same remainder on both branches. Close rejection
at the inactive cut. Entry plus the initial budget equals the plan
total at (2²²,15), even for runs that skip all 2²⁵ scans.

Apply fixed-hash segment soundness to the full fuel limit and restore
the block charge to the residual. A strict cycle bound excludes fuel
exhaustion. Combine with separate key generation and verification
bounds by cases on the program.
