# Load-scaled checks for a common Late.direct page

For a width `u`, let `c(n,k) = F_n * choose(n,k) * (u-1)^(n-k)`
on `0 ≤ k ≤ n`, with the fee multiplier `F_n` of the original proof.
The contribution of origin `k) is `c(n,k) * P_n(k)`.
A choice of positive scale `s(n,k)` gives a common page `X`
for a block `B` if

```
s(n,k) * P_n(k) ≤ X(k)       for every n ∈ B and k ≤ n.
```

This implies the single exact block bound

```
Σ_{n∈B} Σ_{k≤n} c(n,k)*P_n(k)
  ≤ Σ_{k≤max B} X(k) * Σ_{n∈B, k≤n} c(n,k)/s(n,k).
```

Multiply each supplied page inequality by its nonnegative
`c(n,k)/s(n,k)` and switch the two finite sums. A scanner or Lean
checker with rational scales can compare cross-products of nonnegative
integers once their denominators are proved positive. The formula has
no division at an origin outside a row's domain. One final ceiling
shows an integer block bill. The precise existing `pooled_le`
interface works with row bounds. A block-only invoice needs a companion
finite-sum theorem at that consumer.

The pointwise maximum over the normalized openings is the least
admissible `X` for these scales. The coefficients in the right-hand
sum are nonnegative, so this maximum gives the minimum feasible charge
for a fixed block and choice of scale. The test compares:

- Power scale `s(n,k)=1/U_n`, with `U_n = 2^(38*n-151)`.
- Fee scale `s(n,k)=F_n*(u-1)^n`. The residual fee coefficient is
  `choose(n,k)/(u-1)^k`. The scale can be shared by all origins
  at a given load.
- Origin fee scale `s(n,k)=c(n,k)`. The residual coefficient is
  the number of loads in the block that reach origin `k`.
- Published-cap origin scale `s(n,k)=c(n,k)/T_n`, where `T_n`
  is the published positive tick cap for that row. The residual
  coefficient is the sum of those caps over loads reaching the
  origin. If the common page sums to at most one, even each
  separate published cap follows.
- For reference, the scalar maximum of the already weighted row totals.
  That bound has no independently shared opening page. It is a check
  on the arithmetic budget.

For fixed width and number of blocks, the optimal partition over
contiguous loads follows the recurrence
`D(b,j) = min_{i≤j}(D(b-1,i-1)+C(i,j))`,
where `C(i,j)` is the integer ceiling of the least admissible
block bill. Initialization is zero at the empty prefix with no blocks.
The last block in every partition has such a left endpoint. Removing
it leaves exactly a shorter prefix partition with one fewer block.
Conversely each recurrence choice appends one legal interval.
This proves equality of the minimum by induction on the prefix.
Widths share only the total cap. Convolve their three minimum-cost
tables by block count, keeping the six earlier published row charges
and the fixed projection and incomplete charges. All comparisons can
use rationals and exact integer ticks.

## A condition for reusing a recurrence proof

A small page alone supplies no induction across the loads. Let
`v_n(x)` be the actual nonnegative suffix value at a reachable state
`x` for load `n`, let `pi(n,x)` be its shared state, and let
`b(n,x)>0` be its normalization. For a linear transition with local
constant `d_n(x)` and nonnegative weights `w_n(x,y)`, the normalized
recurrence has local constant `b(n,x)*d_n(x)` and coefficient
`b(n,x)*w_n(x,y)/b(n,y)` on the normalized successor value
`b(n,y)*v_n(y)`. This is an exact derivation by distributing
the scale, writing `v_n(y)` as the normalized value divided by the
positive scale, and collecting equal projected successors. A shared
upper check on a projected row is sound if its terminal constant
dominates the normalized terminal and its coefficient for each
projected successor dominates the total contributing normalized
coefficient. Induction applies on the decreasing remaining block
index. Equal projections of multiple branches require the sum of the
coefficients. If a row uses a maximum, apply the comparison to each
actual branch before taking the maximum. If it uses upward rounding,
also carry the corresponding positive rounding slack or compare the
rounded row directly.

In particular, a scale constant on all states for a fixed load only
rescales the terminal and local constants, since it cancels in the
successor ratios. A scale indexed by origin can be made constant along
a path by carrying the original origin in the state, at the cost of
replicating common suffix work. Alternatively it can be applied only
at the opening fee adapter, leaving the suffix state and checks
unchanged. The latter keeps the shaped kernel estimate. It does not
supply shared recurrence checks. A size plan needs the new checks to
replace the old LateDirectChecked provider and must include the
retained shared banks.

## Exact results on all 66 page openings

Openings use the existing g6elm unrounded-intermediate Python model at
`3c6b03246fcb4370ace06f8b7f796e4f4f17affb` with bank source pin
`2a3215ed5d`. For each load from 7 through 28, apply the model's
`solve` schedule and record the opening vector before the last
binomial sum. The load-28 calculations give the existing control
values 5,296,470, 2,559,655 and 24,225 ticks. Independently
repeated model runs at loads 22 and 23 gave identical vectors.
The exact minimum-block tables below keep the 16,334,585
published direct ticks for loads 1 through 6. The direct cap is
derived by subtracting the existing 89,609,654 and 384,789,314
late bills from the applicable total.

| Opening scale | Blocks at original direct cap 723,140,559 | Blocks at direct cap 916,012,808 | Blocks at direct cap 1,035,550,472 |
|:--|--:|--:|--:|
| Power | 29 | 19 | 15 |
| Fee | 18 | 8 | 7 |
| Origin fee | 21 | 9 | 7 |
| Published-cap origin | 8 | 4 | 3 |
| Maximum of already weighted scalar rows | 20 | 8 | 6 |

The last two columns use total late caps 1326 and 1440 respectively.
The latter uses all the shared headroom with the original nominal
low cap, so it cannot also fund a looser low route. The first
column keeps the old direct cap and needs no additional allowance
from tight Joint. These are minima for the selected model and five
representations of a contiguous-block bound.

At the original direct cap the winning scheme uses the
published-cap origin scale with inclusive block ends
`(12,16,19,22,28)`, `(18,28)`, and `(28)` at widths
16, 32, and 64. Its integer direct price is **721,308,077
ticks**, including the first six loads. The older
`pooled_le` comparison to separate caps can instead be
preserved by requiring each profile to sum to at most one.
On that model the minimum is 18 blocks, split 7, 6, and 5.
The eight-block result uses the aggregate receiving theorem.

The eight-block certificate contains 179 origin entries. Round each
profile entry outward to a multiple of `2^-b`. The inequality
and chosen scales remain the same. Here are the recalculated bills
after one ceiling per block.

| Dyadic denominator | Direct ticks |
| --: | --: |
| 2^12 | 723,995,955 |
| 2^13 | 722,705,762 |
| 2^14 | 721,990,999 |
| 2^16 | 721,475,972 |

Taking `b=13` already satisfies the original direct cap.
For integer cap entries `H(k)`, a row checker can establish

```
2^13 * numerator(F_n) * choose(n,k) * (u-1)^(n-k) * P_n(k)
  ≤ H(k) * denominator(F_n) * T_n
```

for each of the existing openings, where `T_n` is its published
direct tick allowance. All factors are nonnegative and
`denominator(F_n) * T_n > 0`. Divide by these positive factors to
obtain the required profile inequality. There are 1,221 origin
comparisons over the 66 rows, in addition to evaluating their actual
openings. An implementation should materialize the shaped opening
once per row so the comparisons can share it. The 179 cap entries
replace only the invoices. No reduction in recurrence checks
follows without the shared simulation proof above.

This is a numerically feasible RP-2 replacement boundary at zero
additional μG, conditional on the Lean model and checker. It is
inside the existing 1,967,958 raw-byte cut before newer frame and
bank compactions, which need to be subtracted on a matched archive.
It earns no new independent cut and does not replace the rest of
LatePort. No Lean or venue build was run.

## Joint accounting with the low retained rows

The same dynamic program can price the direct profiles and the low
row groups together. At this source pin, take low `pairTicks` at loads
3 through 28. Charge each contiguous low group by its length times
its greatest published ceiling, then add the fixed terminal amount
`117578906/10^6` to obtain `F`. For Late use the published-cap
origin profiles with dyadic scale `2^13`, then add the existing
projection and incomplete values to obtain `L`. Keep the separate
`123/1000` adjustment at the existing `hM1_of_balance` boundary.
Combine the two minimum-cost tables in exact rational units
and require `F + J + L ≤ 9423/2`.

| Joint cap | Low groups | Late direct profiles | F | L | Balance slack |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Published `2530580843/2^20` | 14 | 9 | 1158.171107 | 1133.584116 | 6.394821 |
| Tight `4271/2` | 5 | 4 | 1329.428466 | 1235.309326 | 11.262208 |
| Tight `4271/2`, keeping the old direct cap | 4 | 8 | 1398.742468 | 1143.138628 | 35.609497 |

The first two rows are the smallest group counts in this combined
model. The best solutions one group smaller miss by about
1.669098 and 58.051794 respectively. In the nine-group row
the inclusive low ends are `(10,13,16,25,28)` and the width
16 profile ends are `(17,28)`. Widths 32 and 64 each use
one profile through 28. The direct integer bill is 820,916,744.
The four-low plus eight-direct option retains the old direct cap
with low ends `(11,15,25,28)` and direct bill 722,705,762.
It keeps the low terminal requirement and allocates the tight
joint headroom to the low rows.

The group test only prices the proposed inequalities. It still
needs a common physical low provider over each interval and a
Lean proof of the 66 shaped Late openings. Both use caps in the
existing units. The alternative allocations in this section share
the same slack and are not cumulative savings.
