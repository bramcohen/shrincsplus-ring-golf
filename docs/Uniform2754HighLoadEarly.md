# D1 early dates 1–3

`Uniform2754HighLoadEarly.lean` books the 791 positive cells at review dates t = 1..3 (Lean
j = 0..2) at 13,848 ticks, separately from the main ledger. The carrier argument does not reach
these dates: it covers first-failure dates 4..26 only.

## What the booking rests on (primary's ruling, 17 December)

The per-cell hypothesis `percell` is split in two:

- **757 cells, 13,648 ticks: the CensusMass family.** These cells fit their booked ticks when
  priced by `Link.reviewProjected` at j = 0..2 (Dan's `firstCoverCell`), so `percell` for them
  reduces to `CensusMass` plus a decide on the fit table. By rule: large 726 of 730, dense 19 of
  19, join 8 of 32, narrow 4 of 10.
- **34 cells, 200 ticks: named rule instances.** These cells do not fit under reviewProjected:
  24 join, 6 narrow and 4 large, mostly t = 3, width 64, q 29..38, sizes 5..7. They stay as
  `FirstCoverSound` instances of their archived rules, covering only these cells. The list, worst
  first, is `Uniform2754HighLoadEarlyProjectedCheckMisfits.csv`.

## unitCap enters once

`physCost` (`occurrenceCost`) already contains `unitCap`, and the moment row `M` in `MassBound`
carries it once too. The early generator's fee is the bank weight *with* `unitCap`:
`fee = 10^6 · npos · common · unitCap`. So the weight against `reviewProjected` must be

    w = fee / unitCap = 10^6 · npos · common,

with `unitCap(t) = scale · rate Zm t` (`Alias29Core.lean:2048`, via `:2020`, `:291`, `:290`;
constants in `Alias29Slim.lean`). It depends only on the width tier and is about 1.4–1.6e22.
Multiplying by the fee instead counts `unitCap` twice and inflates every projected tick by that
factor: an earlier check did this and wrongly reported only 39 of 791 cells fitting.

## Named check: float rounding

The archived rule prices were generated in binary64 and long double, while
`Uniform2754HighLoadEarlyRules.lean` states each rule's price as an exact rational formula over
its input tables. The gap between the archived values and the exact formulas is one open
**check**, not a hypothesis: recompute each misfit cell's rule price exactly from its inputs and
confirm the booked ticks still cover it. The 757 projected cells are unaffected, because their
fit is computed in exact arithmetic.

## Configured limits

| File | maxHeartbeats | maxRecDepth |
|---|---:|---:|
| `Uniform2754HighLoadEarly.lean` | 4,000,000 | 20,000 |
| `Uniform2754HighLoadEarlyRules.lean` | 4,000,000 | 20,000 |

They are needed to elaborate the 791-row literal tables and the decide checks over them.

## Files

- `Uniform2754HighLoadEarlyProjectedCheck.py` regenerates the fit table from the D1DATA inputs.
- `Uniform2754HighLoadEarlyProjectedCheck.csv`: every cell with its rule, booked ticks, exact
  projected price, projected ticks and fit, using the archived moment rows.
- `Uniform2754HighLoadEarlyProjectedCheckProfile.csv`: the same with Dan's per-profile masses
  (`total (grid n) mass` with `Profile.quote`, bramcohen-w1-CH24 155ff832). 756 of 791 fit.
- `Uniform2754HighLoadEarlyProjectedCheckMisfits.csv`: the 34 misfits, for Bram.
