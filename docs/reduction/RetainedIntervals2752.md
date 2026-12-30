# Directed coefficient intervals at width 32 and load 29

## Approach

Use the same integer ceilings as [the rank recurrence](RetainedRankPacking2752.md).
For input carry c and free arrival count m, take w = max(8, 62 − 3c − 2m) + 8.
At each outgoing count h let X be the maximum of the 16 mask
ceilings. Choose e = max(0, bitlength(X) − w). For each ceiling x
let q = floor(x / 2^e) and b be one for x > 0 and zero otherwise.
The interval endpoints are

    l = q 2^e,    u = l + b (2^e − 1).

Use u throughout the action at the upper endpoint of a bracket and
l throughout the action at the lower endpoint. Keep both tariffs,
the guards and all rounding directions of [the compact comparison](RetainedCompact2752.md).

## Estimate

The original weighted upper and lower sums before cancellation are
each about 3.27 × 10^13 ticks early and 5.41 × 10^10 ticks in the
middle. For the original trial with a fixed width of 54,
the early price rose by about 0.0284 ticks. To save space, use more
bits for small c and m, where the arrivals carry more weight, and
fewer bits farther out. The absolute error divided by X is below
2^(1−w) whenever e is positive. This local estimate alone cannot bound the total.
Direct integer replay, with
every upper and lower endpoint compared to the original, gives the
following bounds in millionths of a tick including the early spill.

| Band | Floor | Ceiling | Whole tick ceiling |
| --- | ---: | ---: | ---: |
| Early | 46833662780155 | 46833662780156 | 46833663 |
| Middle | 1367698588437 | 1367698588438 | 1367699 |

There are 2,697 rows. The adaptive format needs 4,443,828
hexadecimal digits after dropping implicit leading zero fields.
Each row is one natural number. Binary literals would require four
characters per hexadecimal digit. Base-64 text would need a separate
decoder and a proof about its evaluation cost.

## Proof

For e = 0 both endpoints equal x. Otherwise 2^e ≤ X, so in all cases
0 ≤ l ≤ x ≤ u ≤ 2X, and zero stays zero. Each mask ceiling is
bounded by cap(m) = ceil(4^m · 2^320 / (4096^m m!)). Therefore
u ≤ 2 cap(m) even when a positive x is smaller than 2^e. The
sum bound for a 328-bit field in the rank calculation still holds
when doubled. Thus multiplication by falling factorials and addition
over permitted arrivals stay within each field at both endpoints.

One law row fixes book, mask support, optional compulsory slot,
input carry c and free arrival count m. For each of 16 inclusive
masks compute the packed carry polynomial from the checked profiles
at 2^800. At a given outgoing h take that digit in each polynomial.
Use the existing four-step mask inversion. For each exact D the
integer price is the ceiling of the unscaled count times 2^320
divided by the unchanged denominator. Store groups in order
of increasing h. In each group put the 16 fields q+b·2^w in
order of increasing mask number, followed by the shared 9-bit
exponent. Verify independently at each h and mask number that the
exact integer lies in the interval and that the upper bound is at
most twice cap(m). Implicit leading zero groups are valid only for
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
early   2441705539351323913087005613632525835633692649488082824198906752031722228
middle  71434555563371881863717467841154306192011689560650897050335300087351566
```

Use `--lean` to reproduce the two lists between the interval markers
in `Uniform2752RetainedConcrete.lean`. The aggregate comparisons in
`early_budget` and `middle_budget` use these larger differences.
Checking those comparisons alone does not prove any of the individual
directed costs.

## Law row declarations

The `--tables` switch emits the selectors `t0` through `t13` in
`Uniform2752RetainedArithmeticData.lean` together with their certificates
between the row markers in `Uniform2752RetainedRankPacking.lean`.
Each selector occurs once, before its certificate in the output.
Order the four
books by their first occurrence. Within each book take the plain
law first, then the forced laws by increasing supported position.
Within a law the row number is cM+m, where M is 1 for the top book,
15 for each other plain law and 14 for a forced law. A balanced
tree selects the codes for that row. Prove consecutive segments of
at most four rows by kernel reduction. Adjacent segment proofs
compose by splitting the range at their common boundary. The 14
completed segments thus check every allowed c and m in each table.

## Decoding all 16 masks together

The direct replay with these widths gives early 46833662.78016 and
middle 1367698.58844 to five decimals. The standalone timing for
the largest pair was 13.9 seconds of kernel checking for both
directions together, with peak process memory 4.10 GB. Separate
checking with individual exponents had required 55.3 seconds.
These timings exclude the proof of the decoding formula and the
verification of the law tables.

Let r = w+1 be the stored field width and let B = 1280. To spread
the 16 fields of x, multiply x by the sum of 2^((B−r)i) for
0 ≤ i < 16. The copies do not overlap since 17r ≤ B. Mask the
product with the sum of (2^r−1)2^(Bi) over the same indices.
Offset Bi in the product reads the i-th field of copy i. Each
masked field remains inside the copy since (i+1)r ≤ B−r. Remove
the flag bit separately in each field. Shift all mantissas by e,
and add the flags times 2^e−1 in the upper direction. Distributivity
makes this the series of the 16 directed entries.
