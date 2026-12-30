# Retained inputs at 33de913e3. Completed replay

This closes the two running checks in the
[initial review](https://github.com/bramcohen/shrincsplus-ring-golf/blob/407dbd491984555d9b2304553f97ac98ea93559b/docs/reduction/RetainedInputsReview2752.md).
I used the scripts at 33de913e3badb65d9cab6946e6a5f04c05c094c6.
The direct and terminal arithmetic passed. The paper assumptions
about source identification, the physical correspondence and the
separate Lean obligations remain as in the review.

## Terminal

`Uniform2754WorkerThreeWalkBill2752.py --all` regenerated the input
for every load 6 through 28 and checked the C++ output against
`UPPER[q]` at widths 16, 32 and 64. All 69 pairs agreed. This
comparison inside `regenerate` is essential because the final
conversion itself reads the stored pairs. I also compared the
23 converted rows and three summary lines byte for byte with the
conversion-only run. The row digest was

    26205fd74659aa4628e6cdf0f57ab5f51c3f9fe7927094eccf62c2ff272d3878

I rechecked the cuts in `RetainSourceDefs2752.lean` and each
`refinedTicks` entry against the replay. Add the width ceilings
separately. They give 113464697411 ticks. Rounding after pooling
would give 113464697387. The three small terms add 1382519568,
giving **114847216979** at scale 10⁹.

## Direct

The unpacked `Uniform2754WorkerThreeGroupedPairCheck2752.py` and
`Uniform2754WorkerThreeGroupedPair2752.py` agreed on all 26 rows
and their digest. A whole-file comparison initially flagged line 27.
Only GroupedPair prints a totals line between the rows and digest.
Omitting just that line gave byte equality. The row digest was

    010f49ab0e7b8bac5861187c2ce22435c42a65eee5cf771eea9c847f71e82ae3

GroupedPairCheck with `--last` checked 134160 outputs in 1372800
comparisons. `TicketChainBound2752.py` also passed all 26 loads,
with 2417323 single-slot equalities and 4361803 composite bounds.
Its reachable maxima fit every pair cap. The diagnostic sum was
1016.570548 against 1016.573717. Unfiltered maxima exceeded the
individual caps at loads 15, 16, 17, 18, 19, 20, 22, 25 and 28.
Keep the reachability restriction.

The direct cap is **1016573717** at scale 10⁶. Combining the two
integer caps gives 1131.420933979 and leaves **4.579066021**
below 1136 before fees.
