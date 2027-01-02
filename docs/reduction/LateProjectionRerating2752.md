# Rerating existing Late projection recipes

The Late.direct replacement can have an effect beyond its own
provider. The published outer late cap fixes the sum of direct,
projection, and incomplete bills. A proof of a smaller direct
bill can pay for a weaker projection provider. This note tests
reuse of the existing high-load projection recipes at smaller
loads with the same date and width. It preserves the incomplete
bill and the outer 1144 cap.

## Transport across tariff factors

Fix a projection row at date `j`, width `k), and load `n`.
The existing `packedEnvelope` bounds the tariff of a profile
with coordinates `(a,b,c)` by `C * U^a * H^b * Z^c`.
Here `C` is the existing `packedPrice` and all three factors
are positive. The valid profile grid has
`0≤a≤n`, `0≤b≤3`, `0≤c≤1`, and `b+c≤a`.
The last inequality is also the validity premise in
`packedEnvelope`.

Take an existing checked recipe at the same date and width and
larger load `m≥n`, with new factors `U',H',Z'`.
Write `A=U/U'`, `B=H/H'`, `D=Z/Z'`.
Set

```
R = max(1,A)^n * max(1,min(1,A)*B)^3 * max(1,min(1,A)*D).
```

Then `A^a B^b D^c ≤ R` on the grid. If `A≥1`, replace
`a` by its upper bound `n` and bound the remaining factors
independently over the intervals for `b,c`. If `A≤1`, use
`a≥b+c` to bound `A^a≤A^(b+c)`, then use the same two
interval bounds on the factors `AB` and `AD`. Both
bounds attain their maxima on the abstract allowed grid for
`n≥4`. In the increasing case take `a=n` and the
appropriate endpoints for `b,c`. In the decreasing case
take `a=b+c` and the appropriate endpoints. All the
projected rows have `n≥9`.

The old tariff is thus bounded by
`(C*R) * U'^a * H'^b * Z'^c`. The derived
`Suffix.shared` instance supplies this new factor envelope
at the smaller load through `CheckedRow.upper_load`.
Its normalized opening cap `Q'` uses the smaller load's
binomial weights and the larger recipe's opening grid.
Let `Q>0` be the existing opening cap and `T` the existing
integer row charge. The original receipt proves
`C*Q/2^256≤T`, so multiplying by the nonnegative
`R*Q'/Q` gives `C*R*Q'/2^256≤T*R*Q'/Q`.
Hence a valid new charge is `ceil(T*R*Q'/Q)`.

Carry the same positive denominator, factor floor at one, degree
scale and rank inputs. The new `Shared.census_sum` call takes
`C*R` as its witness price and uses the old tariff proof
followed by this multiplication. The retained larger recipe
has the one new smaller-load opening comparison. Neither the
removed smaller recipe nor its suffix proof is needed for the
old `packedReceipt`, which checks the tariff and pricing
arithmetic independently of the recipe. The shared row dispatch
and total need to point to the new suppliers.

## Pricing against the existing late cap

On source `2a3215ed5d`, I read the 447 published
`packedReceipt` tuples and 50 recipe openings. To price an opening
at a smaller load, use the exact binomial function `ceiling`
from `generators/Uniform2754LateWeightedShare.py` on the retained
recipe's first field. Control checks reproduce every published
charge when each load uses its original recipe, yielding the
existing projection total of 89,609,654 ticks.

Within a fixed date and width, choose a contiguous partition with
ends among the existing recipe loads. Read all lower loads in a
block at the ending recipe. The tile cost is the sum of their
integer charges above. Minimize the cost per count by the
last-block recurrence, then add the 24 date-width tables by
convolution in the number of recipes. The last load at each
date and width must be retained. This screen neither synthesizes
new recipes nor reruns the tariff envelope search.

| Direct allowance | Available projection ticks | Least recipes in this model | Projection ticks with that count |
| ---: | ---: | ---: | ---: |
| 723,609,753, current assembly | 91,171,877 | 50 | 89,609,654 |
| 722,705,762, eight direct profiles | 92,075,868 | 50 | 89,609,654 |
| 670,307,686, exact direct model | 144,473,944 | 38 | 144,435,633 |

All capacities subtract the fixed 384,789,314 incomplete ticks
from the original 1,199,570,944 total. The exact direct schedule
uses one ceiling per separate modeled load and width plus the
unchanged 16,334,585 earlier ticks. Its Lean proof is open.
The cheapest 49-recipe rerating costs 92,113,616 ticks and
misses the eight-profile allocation by 37,748 ticks. The
cheapest 37-recipe rerating costs 153,140,548 ticks.

The 38-recipe plan changes only the following inclusive endpoint
lists. The rest remain as published.

| Date | Width index | New endpoints |
| ---: | ---: | :--- |
| 32 | 0 | 19, 22, 24, 26, 28 |
| 32 | 1 | 22, 24, 28 |
| 33 | 0 | 20, 24, 28 |
| 34 | 0 | 24, 28 |
| 35 | 0 | 22, 28 |
| 35 | 1 | 24, 28 |

The original 50 recipe files total 1,373,313 raw bytes on the
tariff pin and 626,589 raw bytes on the RS-40-era compact recipe
branch `e973295a0`. The 12 obsolete files in the 38-recipe model
occupy **140,476 raw bytes at the compact pin**. This is a gross
ceiling before replacement adapters, declaration shaking and
matched packaging. The plan omits 410 existing per-recipe step
checks, retaining 1,352. The 447 tariff checks and the new
smaller-load opening comparisons remain. Kernel time has not
been measured. The volume is modest after the staged recipe
compaction and provides no multi-MB addition to the wider Late
estimate. No new Lean or venue build was run.
