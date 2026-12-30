# Interior band proof recheck at 2,752 bytes

Reviewed [InteriorJointClosure §§3.3.3–3.4](InteriorJointClosure2752.md)
at branch bramcohen/w2-band-checks-pay, commit 127d50a395, against the
[BandProof fields](../../src/Uniform2752InteriorBandProgramSound.lean)
at 7a725de666. **PASS checks. PASS pay with the support restriction
below.** These are mathematical verdicts conditional on the indicated
coverage, geometry, price certificates, successful matrix construction
and terminal counts. The earlier verdicts on recur and eval stand.
This review does not recompute J3 or certify the kernel in Lean.

## Checks

* The [program](../../src/Uniform2752InteriorBandPhysicalProgram.lean)
  has 72,384 states and 52 allowed endpoints. On an invalid state the
  terminal projection is zero and the guard is zero. This meets the
  unconditional test. No positive final transition uses that fallback.
* Mark the destination by the actual [cell tag](../../src/Uniform2752InteriorBandCore.lean)
  in every block. At previous threshold zero both final blocks can
  and must use tag one even with no exits. Their side bits are still
  zero. This permits precisely flags 0 and 4 at the end. Only the
  first nine implications are needed for [exitMarks](../../src/Uniform2752InteriorBandTraceMark.lean).
* The affecting block of each nonzero code is unique. The backwards
  pending list thus has disjoint local and old keys. In the forward
  direction waiting preserves the key, local consumes it, plain stays
  at zero. This gives the W or V continuation required by
  [link](../../src/Uniform2752InteriorBandPhysicalStep.lean). The side
  of a nonzero transition is recoverable as the low destination flag
  bit. Arbitrary sides on zero weights are harmless.
* The split uses the original mask. Before block 9 a required mask
  plus a freed bit stays on the right even though its evaluated cost
  agrees with that of the quiet mask. For the tail the two retained
  mask masses sum to at most one at fixed run data. This pays the
  product of the four slot maxima once. Sum over actual entering
  and outgoing counts at a compressed pair, retaining the mark.
  No separate maximization by side is needed. The permanent
  [block test](BandCover2752.md) supplies m + forced ≤ 14 including
  all four arrival dates. The [core and tail scales](../../src/Uniform2752InteriorBandMatrix.lean)
  then implement the ratio of successive boundary scales. The
  independent check below verifies divisibility even before restricting
  to reachable counts.

## A support restriction for pay

There is one point to make explicit at the end of §3.4.
[Bill.fits](../../src/Uniform2752InteriorBandBudget.lean) requires the
deduction to be at most basic. At the same time
[grid_sweep](../../src/Uniform2752InteriorBandGridSweep.lean) requires
the full center deduction plus rank for **every** listed first marker.
Zeroing impossible assignment weights and truncating deductions alone
would leave the second obligation open.

Use the following restriction after fixing the boundary counts and
before applying the sweep. Keep the full coverage family for §2.
For payment, for each large set S filter its
[ordered lists](../../src/Uniform2752InteriorBandFirstLists.lean)
by the following test on their monomial. Use the same encoding, fixed
sets, ranks, lengths, denominators and coefficients. Keep only supported
dates. With a the start of the first block, c the entering count and e
its exit bound, require at each marker of date s and rank i

    i + (if s ≤ a+10 then c else max(c−e,0)) < q.

This loses no positive summand. By [chronological rank](../../src/Uniform2752InteriorBandEncodedSweep.lean)
all i preceding markers have date at most s. Their distinct labels
and the indicated centers are disjoint and exclude the actual label
by [first_exclusion](../../src/Uniform2752InteriorBandExclusion.lean).
The union therefore has size at most q−1. The test uses only data
fixed before the assignment order. Equivalently check the last rank
in each nonempty date range. For the triple apply the same test to
its direct monomial, dropping the term entirely on failure.

Restrict the first root of the payment family to these images.
[Encoded](../../src/Uniform2752InteriorBandEncoded.lean) still holds
by construction. Its batch uses the filtered F, while
[Lists.price](../../src/Uniform2752InteriorBandLists.lean) is independent
of F. Thus all the same table caps apply, including an empty list
family. On the retained markers the full deduction is below q and
hence at most the supported basic numerator. For ordinary sites the
boundary count is at most q. For extra arrivals take only shapes
with c + m + forced ≤ q before the label sum, since all these labels
are distinct within the block. The extra deduction c+l is then
below q. Enlarge to the matrix ranges only after the label bound.

## Whole-fiber sum

The revised proof distributes each transition over basic and excess
before assigning heads. This keeps the entire basic contribution at
lag 11 and both contributions at lag 10. The stable within-block move
preserves every feasible label history. The completion test on a
proposed prefix and the fixed run shapes make the last-record and
exit tests available for [Scaled](../../src/Uniform2752InteriorBandLabels.lean).
The immediate exit unit is taken from the first allowance once.
The fresh numerator uses the whole owner interval minus the
excluded interval.

Keep all first alternatives through the first sum even when their
boundary codes agree. The unchanged term includes the immediate
exit. The [mixture](../../src/Uniform2752InteriorBandMixShape.lean)
uses the fair prefix probabilities after the uniform bounds at
fixed route. The joint mask calculation sums the target rank, run
turns and supported arrival days. The [arrival divisor](../../src/Uniform2752InteriorBandArrivalLaw.lean)
counts the extra bits and permutation factor once. The compulsory
bit is already in the first mixture. These sums give the product
over blocks after dropping remaining compatibility tests.

Only the first transition is divided by λ. Apply BandProof.bound
at price/λ and restore λ once before rounding. At 257/256 the
reported 2,224,520,771 ticks give 2,233,210,306 with 6,023,742
remaining. This yields the scaled comparison, with no claim that
the unscaled cost hypothesis follows from it.

The revision's InteriorBandChecksPay2752.py passed. The independent
[checks](scripts/BandProofRecheck2752.py) cover 1,369 tail divisions,
18,304 mask and flag cases and 2,514,660 capacity comparisons against
allocation with nested excluded sets. They test the arithmetic of
the restriction. The geometric disjointness used above is a separate
input.
