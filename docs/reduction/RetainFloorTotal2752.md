# From the shortened lane to the terminal total

## Approach and estimate

Use the width-only route of Uniform2754WorkerThreeWalkBill2752 §6
and WalkReceiptCorrection2752. The existing refinedSum in
RetainRefinedCapsProof2752 gives 114847216979 billionths, including
1382519568 for the first five loads. The high-load thresholds can
be left as a parameter. Use the **same** choice in the grid checks
and in the numerical score.

## Proof and checking cost

For each t with load t.val + 1 from 6 through 19 take settingsAt t.
Then joined_eq_sum identifies joined with the sum of subtotals.
For loads 20 through 28 use the supplied thresholds. The definition
of joined returns measured on these nine indices. Checking this
requires only nine definitional equalities. Apply flightUpper with
the validated grid, Check and ready for this t, then entire. Thus
both cases give the structural inequality used by floorJoined.
Its three integer comparisons give joined at most refinedCap.
Apply joinedBound to obtain the same for measured.

For loads one and two forwardRate is zero. For three through five
the bounds 350957700, 54626071 and 976935797 billionths match
refinedCap definitionally. These inputs have the types of paidThree,
paidFourOnce and paidFive. Sum by monotonicity, apply refinedSum and
compose with measuredBound. No arithmetic reduction of a score is
needed to prove the implication. Keep the small load inputs and the
grid guards explicit to avoid rebuilding independent proof trees in
the arithmetic check. The proof of the implication supplies none of
the 69 numerical inequalities.
