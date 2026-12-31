# A 160-endpoint option for the first-date sieve

Conditional paper variant for the [selected 9,704 bands](Uniform2752InteriorFrozen.md#selected-schedule-with-208-sieve-evaluations).
Keep the plan, predecessor tests, reference grid entries, matrices and
tick files at `39ec35d029`. The new calculation reduces the number of
physical sieve evaluations from 208 to 160. It does require extra
coordinate comparisons. There is no kernel timing claim.

## 1. Prices to certify

Take the 25 rows of OFFSETS in [the check](scripts/BandSieve2752.py).
At load q the endpoints are q plus these offsets followed by 2q+4.
Use the next endpoint at or above the requested rate r. Only the
nontriple branch changes. For each endpoint R prove the original sieve
bound at R with its own legal marker choices. This bounds the physical
sieve at every r in that interval by using the **same** choices. The
rate dependence for each such choice is a product of nonnegative
factors max(0,r−l), hence bounded by the product at R. Optimization
over the choices need not be monotone. No extra samples are required.

Call the resulting 3 by 7 table A(q,r). Write B(q,r) for the original
reference grid table used by the band recurrence. For this proof B is
a list of constants. Its consistency with the numerical recurrence
is required. A separate physical upper-bound proof at its 208 samples
is unnecessary. The Python check computes both tables to reproduce
their entries.

## 2. Restrict to the rates of a band

Use k for width index, u = 16·2^k, j for first date, e for upper exit
cap. Take the first class f to be the first nonzero basic site minus
j+1, clipped to [0,2], as in [value](scripts/Uniform2754WorkerThreeInteriorFold.py).
For the nontriple branch only sites j+1 through j+9 occur in the
two front maxima of [rates](scripts/Uniform2754WorkerThreeInteriorPrices.py).
Every donor date t = s−h with 10 ≤ h ≤ 19 is strictly earlier than j.
The rule there depends only on whether zero, one or two of the basic
entries at t and t+1 are nonzero. Indeed adjustments are made only
after the nonzero test and cannot erase a positive entry. For negative
t use zeros. Otherwise the donor in units of ALPHA is respectively
zero, (0,1) or (1/2,1/2), followed by zeros.

Allow every donor flag. The lag forms, sums and maxima in
[transport](scripts/Uniform2754WorkerThreeEarlyPrices.py) are monotone
on nonnegative donors. Hence the maximum over nonzero basic sites of

    ceil(basic(s) + e·[s≥11] + initial_extra(u)·[11≤s≤14]
         + transport(False,rows)/ALPHA)

bounds early and late. Use zero for an empty maximum. The nested
ceiling in rates agrees since ceil(ceil(U x)/U) = ceil(x) at positive
integer U. Call this bound R₀. The actual rate is at most R₀ since
only nonnegative deductions are made. The replay checks R₀ ≤ 2q+4.

For each band choose λ ≥ 1, rounded up to a millionth, just large
enough for the following 7(R₀+1) comparisons.

    A(q,r)[f,z] ≤ λ B(q,r)[f,z]       (0 ≤ r ≤ R₀, 0 ≤ z < 7).

When B is zero require A zero. Use λ = 1 on the triple branch.

## 3. Put the factor outside the numerical recurrence

The [mix](scripts/Uniform2754WorkerThreeEarlyBlocks.py) is positive
linear. Maxima across grouped center counts preserve the inequality
with this single λ. A represented path has exactly one first-date
factor. Use the comparison there and pull λ outside its nonnegative
path price. Other blocks, including the one exceptional slot chosen by
mix, have their original prices. Summing gives at most λ times the
sum of reference prices. Equivalently divide the physical schedule
mass by λ when establishing the reference mean bound, restoring λ
before applying coverage. This comparison precedes the numerical
upward roundings. It does not use ceil(λx) ≤ λ ceil(x).

Thus if the reference price sum is bounded by X/D, use λX and λt for
the numerator and ticks in [joint_of_route](../../src/Uniform2752InteriorBandRoute.lean).
Multiply each [checkTicks](../../src/Uniform2752InteriorBandTicks.lean)
inequality by its own λ. The unchanged spill and weighted tick totals
are

    3752528 + 2526828315 + 91292378.880888
      = 2621873221.880888 ≤ 2503.3 · 2^20.

Run `python3 -I -B docs/reduction/scripts/BandSieve2752.py` from the
repository root. This verifies the rate range, coordinate comparisons
and totals from the tick files. It does not verify physical coverage,
the 160 endpoint proofs or the reference price recurrence.
