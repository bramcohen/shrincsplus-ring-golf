# Exact check of the transport rows (`2,752`)

`src/Uniform2752LargeFirstReadTransportSpec.lean` states
`FirstCover.Tariff.Board.TransportSpec e j b`. It covers:

* the nine endpoints `e`;
* `j < 36`, with `supported 1 j b`, which gives 612 triples.

Each triple carries 194 inequalities, 118,728 in all:

* 40 ordinary, at `6 ≤ s ≤ 45`;
* 152 arrival, at `6 ≤ s < 44`, for each `i < 4`;
* 2 guard.

[RetainedTransportCheck2752.py](scripts/RetainedTransportCheck2752.py)
transliterates `wireBill` from the Lean: `basicPrice`, `exitPrice`,
`nearReserve` and `rootRate`, whose rates are `rho`, `direct` and
`tripleDirect`. It also transliterates `wireCost`, which is
`Uniform2752InteriorBandTransport.transport` over `wireRows`, with the
reference `coeff`, `paths` and `lagRows`. The tables `dated`, `donor` and
`rates e j b` (`arrive` and `guard`) are parsed from the Lean sources in
`src/`, and no other script is imported. Comparisons are exact.

The script takes each `maxdot` over the entrywise-maximal rows of its table.
Every price is nonnegative, so this leaves the maximum unchanged. The tables
shrink to 48 path rows without a guard, 130 with a guard, and 2 to 7 rows for
each of lags 14–19. On 300 random price vectors per table, the reduced and full
maxima agree.

## Result

All 118,728 inequalities hold, and 7,971 of them hold with equality:

| Part | Equalities | Least positive room (rhs/lhs − 1) | At |
|---|---:|---:|---|
| ordinary | 7,308 | 7.7e-8 | (1, 8, false, s = 43) |
| arrival | 627 | 1.8e-6 | (2, 16, false, s = 36, i = 0) |
| guard | 36 | 1.1e-5 | (3, 6, true, up) |

Because of the equalities, a proof must evaluate `wireBill` exactly, with
no rounding toward the bound.
