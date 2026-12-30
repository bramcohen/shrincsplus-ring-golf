# Directed coefficient intervals at width 32 and load 29

## Approach

Use the same integer ceilings as [the rank recurrence](RetainedRankPacking2752.md).
For a nonnegative ceiling x take e = max(0, bitlength(x) − 54) and
q = floor(x / 2^e). Store q in the low 54 bits of a field and e in
the next nine. The interval endpoints are

    l = q 2^e,    u = (q+1) 2^e − 1.

Use u throughout the action at the upper endpoint of a bracket and
l throughout the action at the lower endpoint. Keep both tariffs,
the guards and all rounding directions of [the compact comparison](RetainedCompact2752.md).

## Estimate

The original weighted upper and lower sums before cancellation are
each about 3.27 × 10^13 ticks early and 5.41 × 10^10 ticks in the
middle. A nonzero e gives relative error below 2^−53. Eleven blocks
at this scale suggest under 0.081 ticks of early error. The estimate
omits the intermediate rounding steps. Direct integer replay, with
every upper and lower endpoint compared to the original, gives the
following bounds in millionths of a tick including the early spill.

| Band | Floor | Ceiling | Whole tick ceiling |
| --- | ---: | ---: | ---: |
| Early | 46833662807899 | 46833662807900 | 46833663 |
| Middle | 1367698588481 | 1367698588482 | 1367699 |

There are 2,697 rows. The 54-bit format needs 7,790,246
hexadecimal digits after dropping implicit leading zero fields.
Each row is one natural number. Binary literals would require four
characters per hexadecimal digit. Base-64 text would need a separate
decoder and a proof about its evaluation cost.

## Proof

For e = 0 both endpoints equal x. Otherwise 2^e ≤ x, so in all cases
0 ≤ l ≤ x ≤ u ≤ 2x. In particular zero stays zero. The sum bound
for a 328-bit field in the rank calculation still holds when doubled.
Thus multiplication by falling factorials and addition over permitted
arrivals stay within each field, even at the upper endpoint.

One law row fixes book, mask support, optional compulsory slot,
input carry c and free arrival count m. For each of 16 inclusive
masks compute the packed carry polynomial from the checked profiles
at 2^800. At a given outgoing h take that digit in each polynomial.
Use the existing four-step mask inversion. For each exact D the
integer price is the ceiling of the unscaled count times 2^320
divided by the unchanged denominator. Store consecutive codes in
order 16*h+masknumber. An individual code has a mantissa and a
9-bit nonnegative exponent. Recover the price interval directly
from them. Verify independently at each h and mask number that the
exact integer is in this interval and the upper bound is at most
twice the price. Implicit leading zero codes are valid only for
price zero. The proof uses decidable comparisons in the kernel,
so the Python choices of exponent and mantissa carry no trust.

The price of every mask, every flag coefficient and every term of
the terminal vectors is nonnegative. By induction from the terminal
vectors, each ordinary or modified update is monotone in the law
coefficients and in the successor vectors, with its positive divisor
and rounding direction held fixed. The initial binomial dot product
preserves both orders. Subtracting the lower action from the upper
action therefore increases the directed difference weakly, including
when the lower action is zero. This argument uses separate evaluations
at the two endpoints. It requires no order between different tariffs.

## Reproduction

Run the replay from the repository root with assertions enabled.

```sh
python3 -I -B docs/reduction/scripts/RetainedIntervals2752.py
```

The script verifies both endpoints separately on all 612 active pairs.
The difference totals before dividing by 2^345 are

```text
early   2441705540800360326957194023340469208425489542148418369803624754507426543
middle  71434555565702921203072125718748550197572470896993934017015195993742651
```

Use `--lean` to reproduce the two lists between the interval markers
in `Uniform2752RetainedConcrete.lean`. The aggregate comparisons in
`early_budget` and `middle_budget` use these larger differences.
Checking those comparisons alone does not prove any of the individual
directed costs.
