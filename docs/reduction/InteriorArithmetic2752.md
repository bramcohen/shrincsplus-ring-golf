# Interior H — arithmetic-only evaluator

This evaluator replaces [InteriorLoadBound2752 §4](InteriorLoadBound2752.md#4-exact-batched-ceilings-with-no-table-of-quotients)
and the [shift-based cost model](InteriorLoadCost2752.md).
It keeps the load formula from §§2–3 and the sums from §5.
Lean 4.33.1 supports direct kernel reductions for bitwise
operations and shifts. The arithmetic version below simplifies
the proof by packing only additive rows. Supply large powers
of two as shared numerals or build them by multiplication.

## Where to pack

1. Keep a list of sampled rates per load. Tabulate F₀(r)=1,
   Fₜ₊₁(r)=Fₜ(r)·(r−t) using natural subtraction. Split the
   rate list by the threshold intervals of §2. Drop rates
   with r<m+k from the active interval. Use the same k for all
   remaining rates in it.
2. Share A and Z of §3 across those rates. Advance A and Z
   by the level recurrence in [the cost note](InteriorLoadCost2752.md).
   Retain the terminal ratio test. With Z>0 and precomputed
   Z−1 use (A·F_{m+k}(r)+(Z−1))/Z with Nat division. Check
   the result <2^224, rejecting on failure. This requires
   no universal assumption A≤S·Z. The additional proof
   for the reciprocal calculation disappears.
3. Store the answers for each h as an ordinary vector in
   rate order, zero outside the contributing intervals.
   As k increases the intervals move to lower rates, so one
   can prepend a whole interval at a time, including gaps of
   zero cost. Keep the pointwise maximum for each short menu
   and the running maximum at each long key in this form.
   At i=0 use the exact gap rule. Use direct comparisons on
   scalar naturals, with a separate empty-vector case.
4. **Pack only when applying column weights.** For a nonzero
   vector shared by a sparse row, fold from the right by
   digit + D·acc, with D=2^448. Add the resulting number
   times each coefficient to its column accumulator. A zero
   vector contributes zero without traversing its columns.
   For each fixed h and lane the sum of all weights is below
   2^220+2^35 by the [weight checks](InteriorLaneWidth2752.md),
   so the digit is below 2^445. Require the same sum check on
   any changed cover. The identity of packed and scalar sums
   follows by distributivity followed by this no-carry bound.
5. At payment extract successive digits by z%D and z/D.
   Divide each upwards by 91·26^i separately for the two
   types. Repack for the remaining column additions or keep
   scalar digits for the small rounded handoff. The same
   bound holds since each payment division can only decrease
   a natural number. Sum the suffix columns at fixed h, then
   maximize over h on extracted digits. Pack outgoing 16-bit
   shares by the same fold with base 65536.

## Sizing check

An independent arithmetic replay on the tuned grid gave the
following counts. The reference version packs each nonempty
row separately and repacks after payment.

| Operation | q=28 | All loads |
|---|---:|---:|
| Shared emitted levels | 96,903 | 664,197 |
| C scalar level ceilings | 569,801 | 4,056,921 |
| M scalar max comparisons on nonempty vectors | 814,944 | 6,733,879 |
| P digits folded before weighting | 935,831 | 7,566,674 |
| U packed weighted updates | 382,630 | 3,642,909 |
| T digits paid | 19,084 | 264,400 |
| J nonempty payment vectors | 1,468 | 26,032 |

At three operations per level ceiling, one per max comparison,
two per fold digit and weighted update, six per payment digit
(div, mod, add, div, mul, add) and one per payment vector,
3C+M+2P+2U+6T+J is 5,277,241 at q=28 and 42,936,240 over
the grid. These are arithmetic counts only. They exclude interval
and coefficient setup, guards, zero checks, list traversal,
the last suffix additions and digit extraction, and kernel
reduction overhead. Reusing the previous packed row when the
running maximum stays unchanged saves folds. No particular
kernel time follows from the counts.

The 208 sampled arrays matched the original calculation at
all 4,368 outputs. The rate and h maxima in this check were
computed on individual integers. The high-cost inner loops
used no packed bitwise operations.
