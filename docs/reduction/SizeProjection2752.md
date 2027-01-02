# Sharing the projected charge across widths

## Choice of approach

For RP-2, keep the existing projected proof boundary if replacing
the whole family turns out to be too expensive. Reuse the same
Recipe fields at multiple widths, but check each row on its own
terms. There are two independent ways to reduce the witness cost.
Round up each value before propagating it to earlier stages, and
choose some stages using the largest rates across widths. The
first option alone needs the fewest changes to the existing proof.

This is an estimate. No new checker, Lean evaluation or saving in
a venue package is claimed. All three options replace the same
bytes. None can be added to a cut that already removes these files.

## Measured baseline and estimated storage

The arithmetic replays use the sources at
`2a3215ed5da29177fb4c67402fa3bcd2501de380`. For the size comparison
use neon-3's later compacted modules at
`d424a5913b68f4d3f57d6091bfe049572584ea40`. I measured 599352 raw
bytes in the 50 Uniform2754LateWeightedShareR*.lean modules,
excluding the codec. Of these, 440999 are inside the decRecipes
string literals, excluding both quotes. To reproduce the latter
count on that tree, sum the lengths of the first capture of
`decRecipes "([^"]+)"` in each file, in bytes. This comparison
leaves all stage declarations, bound statements, shared receipts
and the codec outside the saving.

The following payload sizes are estimates using five ASCII
characters per 32 bits, padded once at the end. The stage and
cell counts are measured by the Python replays. A check means one
stage or cell of the existing recurrence per width. It is an
estimate of kernel work, without a timing or memory claim.

| Choice | Stored stages | Stored cells | Stage checks | Cell checks | ASCII bytes | Gross reduction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Separate | 1762 | 36984 | 1762 | 36984 | 175845 | 265154 |
| Common suffix | 1108 | 21924 | 2412 | 50724 | 90835 | 350164 |
| Common throughout | 463 | 9678 | 1389 | 29034 | 39975 | 401024 |

The decoder would need a list of endpoints, offsets and a way
to fill unused fields with zero. Its cost and any change in the
size of declarations, numbers or imports remain gaps. The
common suffix increases stage checks by 650. If checking time
is tight, the separate option avoids that increase.

## What is checked

Use the existing 68-bit field layout of Uniform2754LateWeightedRecipe.
At precision p, take the ceiling a of the target times 2^160.
Set d to the maximum of zero and the bit length of a minus p.
Take x to be the ceiling of a divided by 2^d. If x equals 2^p,
halve x and increment d. This preserves the rounded value and
gives an upper bound x times 2^d divided by 2^160. The stage
construction then uses this value to recompute the vertex and
all earlier stages. Rounding an old solution in place would
leave those earlier obligations unchecked.

Store p bits for x, eight for d and five for the vertex. The
replay checks these ranges, copies x into the low end of the
53-bit slot, restores the shift at bit 53 and the vertex at bit
61 and checks equality with the complete generated word. The
order is cases(j,t), including only the depths and flags used by
the existing checker. Each stage has a further 12 bits for
excess and 18 for tail. These range checks use the unshifted
tail. A decoder assuming a minimum of 65537 would be incorrect
for the common plans.

For shared witnesses, propose a stage with each component of
point replaced by its maximum at widths 16, 32 and 64. Return
to the original rates and test the same steps with plan at
each width. In particular the discrete vertex inequalities
must still hold. There is no reliance on monotonicity in width.
For an endpoint m use Suffix.shared for each actual load n
through m in its interval. Recompute the binomial opening with
that n and width, and the profile envelope with n and the
endpoint factors. Round each receipt up individually. The
total covers all 447 projected receipts in each scenario.

## Prices

Run the scripts below with `python3 -IB` from the repository
root, under `docs/reduction/scripts/`. Figures here are measured
by exact integer and rational replay. The corresponding Lean
claims are gaps.

* `size_projection_rows_2752.py` keeps the 50 endpoint plans and
  uses 16 bits. It reads the original packedReceipt calls, checks
  the factors and tariff fractions and reconstructs the old
  tick allocations. The new sum is 89165031 ticks. All 447 rows
  fit their existing allowances, leaving 444623 ticks in aggregate.
  Keep the published sum 89609654 and charge zero extra μG.
  Changing the ceiling requires regenerating its packedReceipt.
* `size_projection_suffix_2752.py` uses 12 bits. For dates 32
  through 35 use the actual width for point dates below eight.
  The transition at stage seven can query date eight. The script
  checks identical steps from stage eight onward. For dates
  36 through 39 use the common proposal throughout. Each width
  gets its own opening, even with identical plans. The 23 groups
  total 87840913 ticks, leaving 1768741 ticks below the published
  sum, with zero additional μG. Reassign row ticks, then weaken
  the total to retain the existing weightedProjection interface.
* `size_projection_2752.py` uses 12 bits and 13 common plans.
  Its projected bill is 241205852 ticks, an increase of
  75798099/524288 μG. With direct 723140559 and incomplete
  384789314, the total is 1349135725 ticks. This exceeds
  pooledFitTicks by 149564781 ticks. It fits the conditional
  L = 1326 allocation in SizeBalanceBlocks2752.md with 41276051
  ticks left. That allocation requires retaining the stronger
  joint result and meeting F = 1250. The eight-bit direct
  trial alone would still miss the old limit by 114580092 ticks.

The separate option could keep the current weightedProjection
statement. A changed grouping needs updated SharedRows, tariff
tests and sum. Any increase above the current total needs a
revised budget at the call to pooledFitTicks or its general
version. No amount left in one scenario is available in another.

## Checking the shared suffix once

There is a way to reduce the kernel estimate further. The
`size_projection_transfer_2752.py` replay measured that width
16 attains both point maxima at all 99 pairs of date 8 through
40 and distance 2049, 1024 or 1023. This fails at date seven
and distance 2049. There the first component is zero at width
16 and 141872468101/281474976710656 at width 32.

The proposed transfer is at the evaluated inequality, before
`tail.pay` in `stage_pay_load`. Fix the actual load and width.
Use `full_sum` at this width and the endpoint's slot bound y.
Put x equal to the lesser of the inactive count and y. For a
fixed date and equal grid, both entries of `rates` are monotone
in the two point prices, since U and L are at least one. By
`Rates.expand`, evaluation equals plain times (y − x) plus old
times x. Both weights are nonnegative. This avoids an invalid
comparison of the signed slope old minus plain.

Use `Rates.eval_line` and `Rates.eval_cross` on `Stage.extra`.
The pair product is monotone since both factors are nonnegative.
The near, far, pair and mode weights are unchanged and nonnegative.
Sum over the modes and survivors with `Stage.eval_full`. This
bounds the evaluated quadratic at the actual width by the
one checked at width 16. Now apply its tail bound. In the
backward induction use the actual width for stages zero through
seven and the width-16 pass at every later stage. With the same
recipe suffix the grid agrees since the start, last date and
factors agree. Keep the opening test at the actual width.

The transfer lemma, grid agreement and all Lean applications
are gaps. Conditional on them the replay counts 1172 stage and
22980 cell checks for the 23 groups, or 671 and 13110 for the
13 groups, plus the fixed point comparisons. This changes no
price or stored field. It does not imply that the vertex of a
quadratic at a different width is the same.
