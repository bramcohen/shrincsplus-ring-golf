# RL-27 and the support of installed charges

## Approach and estimate

Before constructing the per-location partitions, check the inequalities
they imply under the installed classifier. The following are exact bounds
from the source definitions in ReaderInstalledLiveFees2752, ReaderLiveFees2752,
ReaderPath2752, Windows93, Uniform2754Menu and Uniform2752FinalPExtMeterRates.
The proposed check uses rational kernel reduction for the constants. No
probability estimate or timing measurement is used.

## Worked argument

Let n = Q − 6 ≤ 2^127. All comparisons hold pointwise, including on
unusable copies by extension by zero. Write D, M and A for installedD0,
installedM and installedA. A classified deep step implies DeepEvent,
hence HitDQ. A low step also requires HitDQ. Guard and upperI are absent.
Every upperS step requires HitUp. Therefore

    H0 ≤ (m + floorQ) n D
    Hu ≤ rateP0 n A
    Z ≤ M.

For the first bound, upper-bound each deep and low step indicator by D,
then sum. For the second, upper-bound each upperS indicator by A.
For the third, a middle classification requires HitMid. Apply
hitMid_iff_mid after identifying GD.Δ and GD.gate with the installed
layer and gate. Each classified step contributes one occurrence to
middleCount, even when the same query is seen more than once.

The exact factors (m + 1/2^128) 2^127 and 2^127 / (131 × 2^121 − 33)
are strictly less than one. Here m = floor((2^64 + 130)/131) / 2^185
and 0 ≤ readerGamma = m / (1 − 24m) < 1. Summing gives a reverse bound
on each proposed transfer. Each total is nonnegative, so eD, eM and eA
force the respective hit totals to vanish. Conversely if there are no
hits then the transfers hold with zero on both sides.

This is a necessary condition on the existing classifier, not a witness
of an actual hit. No proof of absence is assumed. A route allowing hits
needs to charge eligible trials before observing success and prove the
corresponding fee budget. The installed budget for the original classifier
does not imply that revised budget.
