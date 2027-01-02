# Early loads in the shared Late direct proof

The same direct bound can cover loads 3 through 28. The early loads
can use the scheduled proof consumed by `Ordered.Census.satDirect`.
This permits the new Late provider to supply the conclusion of the
old early-load wrappers through its own schedule.

## Support and induction

Write `n = i.val + 1` for `i : Fin 28`. An opening origin `k` lies
in `0 ≤ k ≤ n`. Each transition on the triangular support has
`k + e + l ≤ n`, and each output index `s` of its rate dot product
satisfies `s ≤ k + e + l`. The openings and all subsequent lookups
therefore stay in range also for `3 ≤ n ≤ 6`. In the fine branch at
any `n ≤ 10`, the high-tail test `10 < k + e + l` is false on this
support. A proof restricted to these fine openings needs only the
active fine continuation. A generic schedule may still supply the
pool fields to its general comparison theorem.

For a shared pool, fix `m` as the greatest load in the interval.
For each flag and count `s ≤ m`, take the maximum of the normalized
invoice `(I + 12) / unitSize n` over the loads in the interval for
which `s ≤ n`. The set includes `m`. Work backwards from the last
page. Use zero after the last stage, and at each preceding stage
take the ceiling of this invoice maximum plus the endpoint
transition applied to the already bounded successor. The pool
transition comparison in `LatePooledEndpoint2752.md` at
`c8ef7abc40beb4d81633f92668f832fac99b7c4e` uses the prefix of
`Packed.pool` and the cancellation of the positive normalization
factors. Its support premise is `k ≤ n ≤ m ≤ 28`. Apply that
comparison and the invoice bound at each backward step. For stage
denominator `D > 0` and successor sum `Y`, the required step is
`D * (I + 12) + Y ≤ D * unitSize n * z`, where `z` is the chosen
integer normalized value. This suffices for the two upward
roundings. Use the actual load in the fine recurrences and in the
opening sum.

## Lean interface

In the context of the existing Late direct fee modules, the
intended compatibility statement is

```lean
theorem direct_le_published (k : Fin 3) (i : Fin 28)
    (h3 : 3 ≤ i.val + 1) :
    acrossDates direct k i ≤ (Six.ticks k i : ℚ)
```

To obtain this statement, supply `Agrees (A b) 28 (Event.width k) b`
for `b ≤ 10`, the installed `Sat.Invoices` proof at `i.val + 1`,
and a natural upper bound `amount` on `Sat.result` for those
suppliers. `Sat.roots` uses `i.val + 1 ≤ 28` and supplies the
opening comparison. `Ordered.Census.satDirect` then bounds the
direct sum over dates 32 through 43. Apply the branch's direct-fee
comparison to `amount`. The width, agreement and invoice premises
apply at the early loads as they do at the later loads. The
published tables at the two lowest loads still use their existing
route. Projection and incomplete charges have separate premises.

## Exact arithmetic screen

At data pin `2a3215ed5da29177fb4c67402fa3bcd2501de380`, I used
exact rational arithmetic in the endpoint-pool model. The
load-3–6 result agrees entry for entry with four singleton groups
and with an independent unrounded backward computation after each
weighted opening is rounded to ticks. The 12 rounded early
openings fit their published pointwise caps. The width-64 cap
at load 3 is attained.

| Load | Width 16 | Width 32 | Width 64 |
| ---: | ---: | ---: | ---: |
| 3 | 1 | 1 | 1 |
| 4 | 25 | 2 | 1 |
| 5 | 567 | 32 | 1 |
| 6 | 5,940 | 360 | 3 |
| 7 | 38,763 | 2,545 | 21 |
| 8 | 180,181 | 12,847 | 102 |
| 9 | 646,413 | 50,184 | 397 |
| 10 | 1,862,560 | 157,738 | 1,253 |

A single interval `[3,10]` gives the same 24 rounded openings as
`[3,6]` and `[7,10]` separately. The dense suffix would have
`2 * 9 * 11 = 198` pool entries per width for the single group,
compared with 324 across the two groups. These counts refer to a
generic schedule with both flags and the nine suffix pages.

Loads 3 through 6 sum to 6,934 ticks against the published
16,334,585. Loads 7 through 10 sum to 2,953,004 ticks against
4,913,016. The combined reduction in the modeled direct allowance
is 18,287,663 ticks. Together with the four endpoint groups for
loads 11 through 28, the direct total is 687,633,772 ticks against
the published 723,140,559. The high-load comparison is aggregate.
To use it, discharge the early pointwise comparisons and sum the
new high-load allowances before comparing with the full direct
cap. The Lean schedule and fee bridge still need validation. The
arithmetic screen gives no package-size measurement.
