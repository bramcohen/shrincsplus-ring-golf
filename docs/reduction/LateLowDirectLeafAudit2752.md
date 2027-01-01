# L.4.3 low-load direct fee and endpoint DP audit

**SOUND** by source inspection at
`0f2ed543ee1346be7121a642dc584fe29b60a3f6`.
The direct fee declarations are
`Uniform2752LateDirectLow345.low_345` and
`Uniform2752LateDirectLow6.low_6`, both under
`Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Low`.
They bound `acrossDates direct k i` by `Six.ticks k i`,
with load `q = i.val + 1`. The former covers q = 3, 4, 5
and the latter q = 6.

For each width and load the proof applies `lowDirect_le`
with the same `lowNum` as the supplied upper numerator.
Its `memoSchedule_ok` proof upper-bounds each invoice by the
checked span page, applies the step bound, then uses exact
lookups on the cacheable simplex or the original page
outside that domain. The width-16 suffix is used precisely at
the steps whose shared width is 16. The pass at the initial
page sums the recurrence numerator, and the census scaling
uses the same load and width as `directFee`. The twelve
kernel decision terms compare that exact rational fee with
the prescribed tick literal. Reading the source table
at zero-based positions 2 through 5 gives these exact caps.

| Width | q = 3 | q = 4 | q = 5 | q = 6 |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 78 | 745,299 | 3,870,819 | 8,189,112 |
| 32 | 6 | 39,544 | 596,996 | 2,774,833 |
| 64 | 1 | 320 | 8,515 | 109,062 |

The additional declaration `Uniform2752OpenWeightedFastDP.endCost`
is a separate source theorem. It asserts
`16 ≤ steps y + steps (2048 - y - g)` for
`1 ≤ g ≤ 6` and `y ≤ 2048 - g`. The algorithm computes
backward incident edges of each endpoint r from the clamped
cover intervals and their reflections. Each predecessor in
`[max 0 (l-6), r)` is already in the array, so its lookup
has been computed. A small independent integer enumeration
using those interval formulas gives steps 0 = 0, steps 2048 = 4
and minimum 16 for each of the six gaps. The point (g, y) =
(1, 0) attains the bound.

The recorded edge `L.4.5` is present in the source import
closure of both direct fee modules, including both the chart
and profile module. The endpoint theorem imports only the
cover side of this argument, and neither direct fee module
imports the endpoint theorem. Keep the statements separately
identified if the row is split. The final `lateDirect2752`
consumer uses exactly the three low-load cases, the load-six
case, and the independently checked higher-load table.

The integer enumeration and source audit supply no VM
build or axiom result. Certified value and Lean source
deltas are zero.
