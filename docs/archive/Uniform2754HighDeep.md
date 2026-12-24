# D1 · High deep charge, scoping

**Target.** Discharge `rest : largeBill (during deepRate) ≤ d/10^6` in [residualLedger](../../src/Alias29Settled.lean) with d = 1038. [Margin](../../src/Uniform2754Margin.lean) already checks scale·1038 ≤ 1136 with scale = 4379/4002. No Lean module proves this hypothesis at any d. [JoinedPrices.ledger](../../src/Alias29JoinedPrices.lean) still takes the 1531 bound, about 1530.20 μG, as the hypothesis `large`. The quantity `deepRate` is an exact average of the `deepAt` indicators over buckets and tickets, so it cannot be closed by evaluation. Each pass needs its transfer argument in Lean and an interval certificate in place of its floating-point replay.

## Value of each pass

The exact subtotals below were recomputed from the five notes. Each difference is a whole number of 2⁻²⁰ μG ticks and agrees with the stated tick counts. The fourth and fifth joins reproduce their saved logs exactly, ignoring line endings. Slippage is after scaling and rounding, relative to 1136.

| Proved through | Exact subtotal μG | d | Scaled | Slippage |
|---|---:|---:|---:|---:|
| Baseline only | — | 1531 | 1676 | +540 |
| First refinement | 1377.627802 | 1378 | 1508 | +372 |
| Second, four tiers | 1115.431649 | 1116 | 1222 | +86 |
| Third | 1069.248859 | 1070 | 1171 | +35 |
| Fourth | 1039.882239 | 1040 | 1138 | +2 |
| Fifth | 1037.018345 | 1038 | 1136 | 0 |

The second-pass menus with three tiers (d = 1132) and two tiers (d = 1220) give +103 and +199.

## Proof order

1. Baseline 1531, the source moments and the cut rules. Every later pass subtracts from this ledger.
2. First refinement, the positive-description argument parameterized by population and the directed contraction.
3. Second pass, four degree tiers 47, 48, 51 and 55. Stopping here costs +86, inside the 140.833386 μG guideline. This is the minimum acceptable stopping point.
4. Third and fourth passes, worth 51 and 33 μG after scaling.
5. Fifth pass last, 330 rows at layers 27–32 for 2 μG. Report +2 slippage instead if its certificates are expensive.

The passes touch disjoint cells, so the ledger can be assembled as a sum of per-pass tick deductions. Each deduction is applied only after its transfer lemma is proved.

## Worker environment

Lean checks need a Linux host. leanmetrics/bin/lean records RSS with `fcntl`, `posix_spawn` and `wait4`. No Lean results or peak memory have been recorded for D1 yet.
