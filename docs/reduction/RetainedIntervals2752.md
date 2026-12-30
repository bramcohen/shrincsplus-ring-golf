# Directed coefficient intervals at width 32 and load 29

## Approach

Use the same integer ceilings as [the rank recurrence](RetainedRankPacking2752.md).
For input carry c and free arrival count m, take w = max(8, 62 − 3c − 2m).
For a nonnegative ceiling x take e = max(0, bitlength(x) − w) and
q = floor(x / 2^e). Store q in the low w bits of a field and e in
the next nine. The interval endpoints are

    l = q 2^e,    u = (q+1) 2^e − 1.

Use u throughout the action at the upper endpoint of a bracket and
l throughout the action at the lower endpoint. Keep both tariffs,
the guards and all rounding directions of [the compact comparison](RetainedCompact2752.md).

## Estimate

The original weighted upper and lower sums before cancellation are
each about 3.27 × 10^13 ticks early and 5.41 × 10^10 ticks in the
middle. For the original trial with a fixed width of 54,
the early price rose by about 0.0284 ticks. To save space, use more
bits for small c and m, where the arrivals carry more weight, and
fewer bits farther out. The relative error is below 2^(1−w) whenever
e is positive. This local estimate alone cannot bound the total.
Direct integer replay, with
every upper and lower endpoint compared to the original, gives the
following bounds in millionths of a tick including the early spill.

| Band | Floor | Ceiling | Whole tick ceiling |
| --- | ---: | ---: | ---: |
| Early | 46833662924867 | 46833662924868 | 46833663 |
| Middle | 1367698588853 | 1367698588854 | 1367699 |

There are 2,697 rows. The adaptive format needs 4,344,314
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
early   2441705546909605384469514990907566187494641019679349121496971999757279338
middle  71434555585103025171376485554085017953889905880126394283189245598887388
```

Use `--lean` to reproduce the two lists between the interval markers
in `Uniform2752RetainedConcrete.lean`. The aggregate comparisons in
`early_budget` and `middle_budget` use these larger differences.
Checking those comparisons alone does not prove any of the individual
directed costs.

## Law row declarations

The `--tables` switch reproduces the law declarations between the
row markers in `Uniform2752RetainedRankPacking.lean`. Order the four
books by their first occurrence. Within each book take the plain
law first, then the forced laws by increasing supported position.
Within a law the row number is cM+m, where M is 1 for the top book,
15 for each other plain law and 14 for a forced law. A balanced
tree selects the codes for that row. Prove consecutive segments of
at most four rows by kernel reduction. Adjacent segment proofs
compose by splitting the range at their common boundary. The 14
completed segments thus check every allowed c and m in each table.
