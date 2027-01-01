# L.4.3 low-load direct fee audit

**Verdict SOUND by source inspection at `0f2ed543ee`.**
The exact roots are `Low.low_345` in
`Uniform2752LateDirectLow345` and `Low.low_6` in
`Uniform2752LateDirectLow6`. Both compare
`acrossDates direct k i` with the same `Six.ticks k i`.

The shared supplier `lowDirect_le` applies the recurrence at
load `i.val + 1`, with `i : Fin 28` supplying the upper
load bound. The invoice-page comparison bounds the original
invoices. Monotonicity in that invoice page, the verified
numeric step and the memoization bound give each schedule
step. The descending schedule shares the width-16 suffix
for dates from 2 through 10 and uses the selected width for
dates 0 and 1. Thus `result_le_shared` bounds the recurrence
by the exact `lowNum` numerator. The supported invoice proof
is supplied at the canonical price table before applying
`Ordered.Census.satDirect`.

For q = 3, 4, 5 the proof exhausts row indices 2, 3, 4 and
width indices 0, 1, 2. For q = 6 it uses row index 5 and the
same three width indices, reducing width to 16, 32, 64.
Each call to the generic bound uses its own computed numerator
by reflexivity and then the corresponding rational kernel
comparison. I extracted these tick entries from
`LateDirectSixFees` by source inspection. The twelve kernel
comparisons were not rerun.

| Width | q = 3 | q = 4 | q = 5 | q = 6 |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 78 | 745299 | 3870819 | 8189112 |
| 32 | 6 | 39544 | 596996 | 2774833 |
| 64 | 1 | 320 | 8515 | 109062 |

## Open-weighted endpoint bound

The other cited root is `Weighted.endCost` in
`Uniform2752OpenWeightedFastDP`. It is a separate inequality
on the tile dynamic program. I independently evaluated the
integer recurrence from its source at that revision. For
i = 0 through 10 and x = 0 through 2^i, I inserted the clipped
interval with endpoints (2x − 1)·2^(10−i) and
(2x + 1)·2^(10−i), and its reflection, whenever nonempty.
For a right endpoint r, each incoming interval with left
endpoint l examines every predecessor from max(0,l−6) to r−1.
The step cost is one when i = 10 and two otherwise.
Starting from steps(0) = 0 and the source default 1000000
gave 69590 predecessor comparisons and steps(2048) = 4.
Among all 12273 pairs in the theorem's ranges, each of the
six gap sizes gave minimum `steps(y) + steps(2048−y−g) = 16`.
This verifies the endpoint arithmetic independently of Lean.

The source prints axioms for all three named roots. This audit
records no VM or axiom result. Keep the listed L.4.5 prerequisite
for integration.
