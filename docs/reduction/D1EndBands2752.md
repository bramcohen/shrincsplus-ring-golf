# D1 terminal price bands at 2,752

## Route selection and estimate

The initial pilot used path and cuts 28, 32 and 44 at their allowed dates. It also
allowed cuts 36 and 40 where permitted and a = max(0,t+22−b) ≤ 2.
Only those six new (b,a) pairs need numerical end folds. For each
one store two end vectors, one at e = 4 and one covering e = 6,7,8.

A numerical comparison on the same two age-2 catalog additions,
grouped endpoint markers and area lanes gave the following costs
in µG. These are projections before final rounding. Moments through
t = 8 use packed words. Dates 9…19 use a numerical replay of the
anchor fold, including the date-specific degree scale. Later dates
use the historical estimate times 11/8.

| Exponents sharing each end fold | End folds | Forest | Area |
| --- | ---: | ---: | ---: |
| 4 / 6 / 7 / 8 | 24 | 451.567 | 25.218 |
| 4 / 6,7,8 | 12 | 454.343 | 25.311 |
| 4,6 / 7,8 | 12 | 476.115 | 25.533 |
| 4,6,7 / 8 | 12 | 484.213 | 25.695 |
| 4,6,7,8 | 6 | 485.328 | 25.907 |

The second row saves half the checks for about 2.87 µG. The last
row saves only six more and costs another 31.58 µG overall. The
band argument below does not require these estimates or a particular
choice of the age cutoff.

## Extending the comparison set to age three

The selected schedule allows a ≤ 3 at both cuts. In a second pilot
with the same estimator through date 25 and historical moments times
11/8 for dates 26…28, extending the two bands gives these changes.

| µG | Through age 2 | Savings | Through age 3 |
| --- | ---: | ---: | ---: |
| Forest | 489.528111 | 13.562429 | 475.965682 |
| Area | 26.589143 | 0.001892 | 26.587252 |
| Combined | 516.117254 | 13.564320 | 502.552934 |

The extra four end vectors affect only t = 17 at cut 36 and t = 21 at
cut 40, since at age three t = b−19. The projected change is therefore
independent of the remaining three dates.

## Pointwise bound

For any interval [l,u] in 0…8, take the price at l if the position
i exceeds a, and at u otherwise. The unmarked component is unchanged.
In the marked component the denominator exponent is

    e·max(0,i−a) + (8−e)·min(2,max(0,a−i)).

The chosen endpoint minimizes this expression. The numerator is
constant, and the grid root is monotone even across a tier change.
Hence the chosen pair dominates all prices on the interval. The two
bands above take [4,4] and [6,8].

## Transfer through the stages

All coefficients and prices are nonnegative. Thus the linear power
polynomial and products of polynomials are monotone coefficient by
coefficient. This covers the repair term by induction on its list
of failed slots. A fresh law is a positive linear combination in
the appropriate price component. The push operator is monotone in
both the law and its source. Induction over fresh labels then gives
the comparison for endDist and summation gives it for tableOf.
Consequently each word kernel at the original prices is bounded by
the corresponding word kernel at the chosen endpoints on the same
input vector. The same statement holds for the pay kernel.

For each of cuts 36 and 40 take a witness to Reach at the upper
prices. Use its very same intermediate vector and top. The seed
with the original guard price is bounded by the upper seed. Use
input monotonicity followed by the price comparison for the first
step. The second step only needs the price comparison. The last
vector inequality is unchanged. This transfers a checked end vector
to every exponent in its band.

## Connection to stored rows

Use the existing `Stored.Ends` and its state space `IncompleteEndFold.End`.
The fine and pooled terms of LateDirectEndRun have a different domain
and no guard seed or Reach field. Here an end vector has arguments for
incoming centers, total labels and marked labels.

Supply the sixteen checked upper vectors on cuts 36 and 40, ages 0…3,
with a Boolean selecting the exponent band. Replace the corresponding
entries in any existing end table. The shared bound gives its checked
field on these entries. The remaining entries keep the original proof.
For example the exact end table is a possible starting table. The
fallback is never numerically evaluated by the stated comparison routes.
