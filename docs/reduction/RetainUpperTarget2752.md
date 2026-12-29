# The published upper numerators fit the exact width targets

## Approach and estimate

Separate the numerical comparison supplied by WalkBill from the
remaining proof of domination. Use the common denominator directly,
so this step is independent of stage receipts. In
scripts/RetainUpperTarget2752.py all 69 comparisons pass. The
largest target has 6501 bits. Even the smallest difference has
1719 bits, at load six and width 16.

## Proof

Let W be the width weight, A the corresponding stage-one deck and
B the stage-seven deck. Put F = A/B. Each earlier stage contributes
one integer factor, so F is the multiplier in RetainCommon2752
evaluated at seven. For the published pair (m,e) read N = m·2^e.
The tick target T in RetainRefinedCaps2752 is quoted in billionths.
With the exact width weight and both deck units, test the stronger
integer inequality

    N ≤ F · floor(T · 2^192 B / (10^9 W)).

The right side is exactTarget by definition, since W is the product
of widthAtom and Load.pooled divided by widthDen. In particular the
floor precedes multiplication by F. Read the pairs in order from
Uniform2754WorkerThreeWalkBill2752.py. Test at each of the 23 loads
and all three widths. If floorScore is bounded by N, transitivity
gives the comparison required in RetainFloorTotal2752. This does
not establish domination by N. That inequality involves all the
source masses and terminal evaluations and remains a separate input.

## Cost

One declaration per load suffices. Evaluate only the three integer
comparisons against exactTarget at that load. Each uses six stage
factors with exponents at most 29, small literal list lookups, one
shift of a 64-bit natural by at most 6437 and a single natural
division for the target. No score, tariff, matrix or population is
reduced. Dispatch using the 23 load indices and three width indices.
