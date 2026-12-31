# One budget for all 95 retained comparisons

At 275c88ebb use the names of SourceTargets, SourceNatural,
SourceZeroCertificate, SourceWalkGrid and SourceWalkReceipt.
The original direct allocation totals 1016.573717 µG.
The published walk allocation after the small payments totals
114.847216979 µG. Keeping the charge 1136.123 µG and the existing
0.123 µG correction, the shared room is therefore **4.579066021 µG**.
This includes the 2.731689021 difference from the intermediate
walk target 117.578906, and 1.847377 from the final addition.
Neither amount can then be spent separately.

## Inputs

Take proposed direct charges D : Fin 28 → ℕ in millionths of a µG
and walk charges B : Fin 28 → Fin 3 → ℕ in billionths. Set unused
entries to zero or count them in the sum. Use these three premises,
where t ranges over Fin 28, i ranges over Fin 3 and q=t.val+1.

    ∀ t, 3 ≤ q →
      zeroNat t * 10^6 ≤ D t * directDen t

    ∀ t, 6 ≤ q → ∀ i,
      widthTotal t i (FixedUnit.total i q (sourceCuts t i t).1
        (sourceCuts t i t).2) * 10^9 ≤
      B t i * (widthDen * populationUnit gridUnit i q 1)

    1000 * (∑ t, D t) + (∑ t, ∑ i, B t i) + 1382519568 ≤
      1136000000000

The output is the unchanged
(∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000.
The hypotheses need not imply the fixed directLimit or firstLimit
checks. They replace those intermediate targets in the retained
argument. Any claim of satisfying an original individual numerator
limit still requires that limit separately.

## Proof

Use [DirectGroupedTransfer](DirectGroupedTransfer2752.md)'s equality
chain only, up to zeroNat/directDen = sourceRow. By directDen_pos,
the first comparison and sourceRow_le give
commonPairRow t ≤ D t / 10^6. Apply zRow_le_commonPairRow.
At q≤2 zRow is zero by accountRate. Rewrite directPrice as the
sum of zRow by the same sum_mul and sum_comm as directOfPairRows
in [RetainAssembly](../../src/Uniform2752RetainAssembly.lean).
Summation gives the direct term (∑ t, D t)/10^6.

For q≥6 use Terminal.width_forward, FixedUnit.forward with
positive_unit, then FixedUnit.total_eq as in receipt. Multiply
through by the positive widthDen and populationUnit and use the
second premise to obtain widthCost (sourceCuts t) t i ≤ B t i / 10^9.
The structural inequality of source_joined is independent of the
chosen charges. Apply [glue](../../src/RetainWidthSplit2752.lean)
with B t 0, B t 1, B t 2 and their sum, then joinedBound.
For q=3,4,5 use respectively paidThree, paidFourOnce and
FiveCandidate.paidFive. Their numerators at denominator 10^9
sum to 350957700 + 54626071 + 976935797 = 1382519568.
For q≤2 measured is zero. Bound all measured terms by B's
width sum plus the corresponding small payment and sum over t.
By measuredBound, dutyPrice is at most the resulting total.

Apply retain_natural with positive 2^500 to the two bounds.
The last premise, divided by 10^9, pays their sum. The correction
123/1000 is added once by retain_natural. Thus no changes to
the exported target, cuts or original probability estimates are
necessary.

## Using rational upper evaluators

For direct use any nonnegative N/L with positive L covering
zeroNat/directDen, and D = ceil(10^6 N/L). For walk, at a fixed
width and load use an integer upper Z on FixedUnit.total and set

    B = ceil(10^9 widthTotal(t,i,Z) / (widthDen · populationUnit)).

Both comparisons follow by division with remainder and monotonicity
of widthTotal. For a scaled rational bound on FixedUnit.total one
may retain its denominator through the same ceiling. In particular,
the old 95 charges plus nonnegative integer increments are sufficient
whenever 1000 times the sum of the direct increments plus the sum of
the walk increments is at most 4579066021. This applies to jointly
evaluated approximations. Excesses of different relaxations tested
one at a time need not add to an upper bound for their composition.

This arithmetic reduction costs no µG. It supplies a criterion
for a faster evaluator. The numerical cost of any such evaluator
and its resource fit must be checked separately.
