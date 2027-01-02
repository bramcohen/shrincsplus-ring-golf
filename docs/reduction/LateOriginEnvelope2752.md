# Pricing common Late.direct pages by origin

This is a paper test of a common opening page for RP-2. It uses Cedar's
finite-origin attenuation and g6elm's exact per-load fee convention.
The retained recurrence, image and endpoint are fixed. The opening
page alone cannot establish a common bound on the weighted bill.

## Exact weighted coefficients

Fix a width `u` and a block of loads `B` whose last load is `m`.
For each `n ∈ B`, let `P_n(k)` be the nonnegative opening value at
origin `k`, and `F_n` the positive rational multiplier converting
the numerator to a tick cost. In existing units
`U_n = 2^(38*n-151)` for `n ≥ 7`.
Write `p_n(k) = P_n(k)/U_n` for `k ≤ n), and use zero for the
extension to `k > n`. Suppose `X(k) ≥ p_n(k)` for each row.
Define endpoint mass and a fee coefficient by

```
Z(k) = U_m * choose(m,k) * (u-1)^(m-k) * X(k)
A(k) = sum over n in B of
       F_n * choose(n,k)/choose(m,k) / (2^38*(u-1))^(m-n).
```

All quantities are rational and `choose(n,k)=0` for `k>n`.
By distributing multiplication and changing the order of the two finite
sums, the block's weighted fee is bounded by `Σ_k A(k) Z(k)`. This
uses the actual per-load `F_n`. If the receiving statement needs an
integer, one ceiling at the end suffices. If integer checks are kept per
load, the exact sum is below the sum of the separate ceilings.

For fixed `n ≤ m`, the ratio of adjacent nonzero binomial ratios is
`(n-k)/(m-k) ≤ 1` for `k < n`, followed by zeros after `n`. At
`n=m) the ratio is the constant one. Positive linear combinations
preserve this order, so `A(k) ≥ A(k+1) ≥ 0`.

## Prefix mass certificate and sharpness

Put `C(j) = Σ_{k≤j} Z(k)` and let `A(m+1) = 0`. The exact identity

```
Σ_{k=0}^m A(k) Z(k) = Σ_{j=0}^m (A(j)-A(j+1)) C(j)
```

follows by expanding `C(j)`, switching the two finite sums and
telescoping the coefficient of each `Z(k)`. It gives an upper bound
using any independently certified prefix caps `C(j) ≤ H(j)`.

One can store caps only at a partition's right endpoints
`r₀ < ··· < rₛ = m`. Inside each bucket, replace `C(j)`
by `H(rᵢ)`, using nonnegativity of the prefix mass. The result is

```
Σ_i H(rᵢ) * (A(lᵢ) - A(rᵢ+1)),
```

where `l₀ = 0` and every following `lᵢ = rᵢ₋₁+1`.
Choose nonnegative nondecreasing caps, replacing arbitrary caps by
suffix minima first if necessary. Given only those caps, the bound
is sharp. Assign mass `H(rᵢ)-H(rᵢ₋₁)` at `lᵢ`, with preceding
cap zero for the first bucket. The resulting prefix mass equals its
assigned cap throughout each bucket and every inequality in the sum
is then an equality. Consequently a total endpoint cap alone can put
all its mass at origin zero. It does not imply attenuation at origin
seven. A bound that attenuates the total at origin seven needs
quantitative information about the preceding origins.

The smallest pointwise opening majorant for these fixed pages is
`X*(k)=max_{n∈B} p_n(k)`. It is admissible and any other admissible
majorant is at least as large at every origin. Because all fee
coefficients are nonnegative, the exact fee obtained from `X*` at
any row is a lower bound on the price of every common pointwise
majorant. This is a necessary feasibility test even when its
recurrence checker remains open. For example, if one proposed block
fails it, extra origin buckets cannot repair that block without a
different page normalization or allowing more ticks. Conversely its
success does not prove the checker or justify removing any old
provider.

## Venue boundary

Use the aggregate replacement at `Uniform2752LatePort`, with the
existing low-load producers and shared banks. The eligible post-RS-08
LateDirectChecked cut is 139 modules and 1,967,958 raw bytes, already
inside RP-2. Reintroducing its rounded check to validate the prefix
caps would keep this cut reachable. The tight joint bound remains a
premise of the shared low/late slack plan. No byte savings are
incremental to RP-2.

The prefix arithmetic requires a single linear pass per width or
block after the opening bound, with at most `m+1` differences and
cap comparisons. That does not reduce the cost of establishing each
opening domination premise. A useful shared-page proof must price
that step by shaped recurrence cells and arithmetic operations.
The outer claim has zero extra cost only if the whole routed fee
stays inside the chosen internal budget.

## Numerical test at loads 11 and 28

I used the Python exact recurrence model already published in
`size_late_exact_2752.py` at `3c6b03246fcb4370ace06f8b7f796e4f4f17affb`.
Read the packed rate and level banks at its source pin `2a3215ed5d`,
use its `solve` schedule unchanged, and record the vector
`root(0,3,k,0,0,0,0)` before summing it at each width. Repeat at
loads 11 and 28. The load-28 per-width ticks reproduce that note.
For the common page, multiply the load-11 vector by `2^(38*17)`,
extend it with zeros, and take the pointwise maximum with the
load-28 vector. In this calculation every extended load-11 vector
is already componentwise below the load-28 vector, so the latter
is the smallest common page in all three widths.

| Width | Separate q=11 ticks | Separate q=28 ticks | Minimum q=11 common-page charge, lower bound in ticks | q=28 mass at origins below 7, floor ppm |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 4,468,564 | 5,296,470 | 35,393,152,063 | 963,320 |
| 32 | 413,460 | 2,559,655 | 3,986,710,556 | 997,612 |
| 64 | 3,297 | 24,225 | 38,226,653 | 999,884 |

For the charge column, divide the common page by `2^(38*17)`,
round each opening entry up, and apply the exact q=11 fee converter.
The aggregate difference due to rounding the entries is less than one
tick, as its bound is `F_11 * u^11 < 1` for each width. Subtract one
from the resulting integer ceiling to obtain a lower bound on the
integer ceiling of the exact rational page charge. The width-16 and width-32 pair costs individually exceed the full
192,872,249-tick stress-test allowance. Width 64 alone spends roughly
38.2 million ticks at this single load with the common page. That
price exceeds the current component cap and needs to be included in
any pooled slack calculation. The width-64 raw result rules out the earlier
origin-seven support assumption: nearly all the q=28 endpoint mass
is below seven in the existing model. A multi-row width-64 block that
leaves both loads in the same group needs to budget this inflation
explicitly or prove a different, load-scaled comparison.

These computations are exact integers and rationals for the Python
model. Correspondence to Lean `lowNum`, the actual checker, and its
kernel resources remain open. No venue files were produced.
