# RP-2. Propagate a checked bound for mantissa rounding

The degree-28 screen in `SizeLateExact2752` compares candidate
root sums with the installed numerators. A separate bound can
price precision loss before building a reduced-precision
table. Use the original pointwise numerator for each degree
and width, with a checked bound on the exact uncompressed sum.

## One outward rounding

Let v be a positive integer tick and let p ≥ 1. Define
`d = max(0, bitLength(v−1)−p)`, and round v upward to
`r_p(v) = 2^d * ceil(v/2^d)`. Set `r_p(0) = 0`. This is
the same integer operation as the mantissa screen.

If d = 0 the result is exact. If d > 0, the bit length
implies `2^(d+p−1) ≤ v−1`. The increase is at most
`2^d−1` because v is integral. In particular

```
v ≤ r_p(v) ≤ (1 + 2^(1−p)) * v.
```

The rational factor is independent of the exponent. Precision
can vary by page, using `lambda_b = 1 + 2^(1−p_b)` or
`lambda_b = 1` for a page stored with exact ticks.

## Original ceilings and accumulated error

Write `x_b = ceil(c_b + A_b x_(b+1))` for the exact tick
recurrence, where the old invoice is retained and every
entry of A is nonnegative. Define the rounded calculation
by `y_b = r_(p_b)(ceil(c_b + A_b y_(b+1)))`. Here `c_b` is
also nonnegative and comes from the exact quotient proof.

Suppose pointwise `y_(b+1) ≤ K_(b+1) x_(b+1) + E_(b+1)`,
with `K_(b+1) ≥ 1` and a nonnegative constant `E_(b+1)`.
Let `R_b` be a proved upper bound for every row sum of A
on the covered domain. Then on that domain

```
y_b ≤ lambda_b * (c_b + A_b y_(b+1) + 1)
    ≤ lambda_b * K_(b+1) * x_b
      + lambda_b * (R_b * E_(b+1) + 1).
```

For the second inequality use `c_b ≤ K_(b+1)*c_b`, the
pointwise induction and `c_b + A_b x_(b+1) ≤ x_b`.
This justifies `K_b = lambda_b K_(b+1)` and
`E_b = lambda_b (R_b E_(b+1) + 1)`. At the terminal page
use `K_10 = lambda_10` and `E_10 = 0`, since both page
calculations have the identical input to the installed
ceiling. The additive term at other pages covers the fact
that scaling by a rational K need not commute with the
installed ceiling. When both calculations have identical
next pages, the same terminal shortcut also applies there.

For exact root sum X in tick units, sum the bounds against
the binomial weights. Their sum is `u^n`, so the rounded
root sum is at most `K_0 X + E_0 u^n`. An exact upper bound
on X may be substituted. Multiply by `unitSize n` before
comparing with the installed numerator. This can certify a
precision schedule using row-sum bounds and an existing
exact-root bound. It also serves as a sufficient screen
for choosing where increased precision is needed, with each
comparison using the slack of its own numerator.

For a common tag or degree envelope, include its additional
bounds before applying the rounding estimate. Checked row
sums, reduced-precision feasibility and packed size remain
open.
