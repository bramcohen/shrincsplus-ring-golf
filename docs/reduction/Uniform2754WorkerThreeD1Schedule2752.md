# Area schedule and dot products for D1 at 2,752 bytes

This supplies the area part of a candidate `Stem.D1.Schedule` for
[the incomplete line](../CHECKLIST.md) and checks the inputs to
[`areaWords`](../../src/Uniform2754IncompleteD1AreaLanes.lean) in Python.
The [forward sweeps](AreaBlocks2752.md) and the coefficient ceilings use
integer arithmetic. The comparison in µG uses the historical numerical
forecast. Each combined forest and area bill still needs a certificate.

## The table

Set `forest L = true` through length 8. The forest's `path L c b` remains
free. The area route minimizes the dot described below. The price column
is in thousandths. X0 gives x at r = 0, X2 gives x at r ≥ 2 and may
also be used at r = 1. In particular X0 is strictly positive, since
[`xOf`](../../src/Uniform2754IncompleteD1CellCheckHat.lean) replaces zero by 1.

| Length L | Height h | Block D | Price | Base B | X0 | X2 |
|---|---:|---:|---:|---:|---:|---:|
| 7 | 7 | 2 | 6 | 1043905/1000000 | 1/1000000 | 1/5 |
| 8 | 7 | 2 | 5 | 1047991/1000000 | 1/1000000 | 1/5 |
| 9–16 | 6 | 8 | 5 | 1081258/1000000 | 1/1000000 | 1/5 |
| 17–32 | 5 | 16 | 5 | 1169118/1000000 | 1/1000000 | 1/5 |
| 33–36 | 4 | 16 | 5 | 1366838/1000000 | 1/1000000 | 1/5 |

The starting point for B was exp(z / 2^h), since the tilt charges a
width of L · 2^h before the residual. The choices use z near 5 for long
lengths and larger tilts at 7 and 8. Only the rational values enter
the check. Outside this table B, price and x can all be 1.

For loads q = 4…28 and dates t = 2…28 the packed gap digits at t+11
are at most 36. For L ≥ 7 the height is 10 − ceil(log₂ L), since
35 − t ≥ 7. [`useForest`](../../src/Uniform2754IncompleteD1Select.lean)
allows lengths 1…6 unconditionally and lengths 7 and 8 only if q ≤ L.
The [schedule](../../src/Uniform2754IncompleteD1Schedule.lean) also treats
short lengths as explicit if travel is insufficient. Including every 7 or
8 with q > L in the dot checks covers those extra cases redundantly.
This explains the four lanes beyond the 56 in the long-length forecast.

## From a lane to a dot product

Use m = 0, Q = 16384 and len = 24 throughout.

| Lengths | S | w | bits | shift | work |
|---|---:|---:|---:|---:|---:|
| 7–8 | 17 | 120 | 68 | 32 | 78 |
| 9–36 | 20 | 104 | 57 | 24 | 70 |

The extra fractional bits over the probe template reduce upward rounding
on small path sums. Both templates satisfy work + 10 + shift = w.

For each lane use the ceiling tables I and E from `sweep_gen.nodeTables`.
The layer fee d/(1+pd) is increasing for d ≥ 0, so the smaller endpoint
exponent gives E ≤ I even after taking ceilings. The script checks this
and the static and coefficient bounds separately from `sweep_gen.run`.
The latter checks the units and the reads. Group starts are multiples
of SD, including zero. The last group is clipped at 2047 and the charged
length is L+D−1 even there. Reverse the returned lists within each group
and retain positions 0…2048−L. For gaps L−1 and L respectively let the
resulting lists be A and C. Then

    N = sum_y A[y] C[2048−L−y],    cap = N / 2^(2 bits).

Each generated LaneFact supplies this cap for its x at every r ≠ 1.
The `laneCaps` theorem and age comparison in `areaWords` allow all first
generations. Write w₀ = L · 2^h, d = residual(q,t+11,h,w₀),
p = price/1000 and Eᵢ = B^(2^(h−i−1)). For a root r ≠ 1 let

    fᵢ(u) = 1 + p (u−1) (1 + x · labelPrice(grid,r,i))
    Uᵣ = product over 0 ≤ i < h of fᵢ(Eᵢ)² fᵢ(Eᵢ²)^(L · 2^i − 1)
    Vᵣ = ceil(2^384 B^(−w₀) Uᵣ cap(L,r) / x^r).

There are two endpoint slots at each level and L · 2^i − 1 interior
slots. Each endpoint has half the interior weight. This gives exactly
the product in [`areaScale`](../../src/Uniform2754IncompletePrefixAreaFactor.lean).
The label uses the least covering root on the terminal grid, computed
by bracketing its integer numerator. At r = 0 the label is zero. Put
V₁ = 0, since `rateOne` gives zero on every route.

At (q,t,L), for each permitted suffix route take its nonnegative
[`rate`](../../src/Uniform2754IncompleteRowsSound.lean) vector R. Choose
`areaPath L` by the smallest of the following words, breaking ties by
the least route number (path 0, then the allowed cuts in increasing order).

    v(R) = ceil(B^d sum_r Rᵣ Vᵣ / 2^132)
    ad(L) = v(R_chosen) / 2^252.

Use zero at unused lengths. Each coefficient ceiling is checked by
(v−1)b < a ≤ vb on the exact numerator and denominator. Multiplication
by Rᵣ ≥ 0 and summation give `capDot ≤ ad` for the chosen route. This
also works for any supplied componentwise rate majorants with R₁ = 0.
The same words serve all tiers. If u(L) bounds every weighted moment
field divided by p^degree, then sum_L u(L) v(L) is the area word at
scale 2^444 in [`areaFields`](../../src/Uniform2754IncompleteD1AreaFields.lean).

The default check evaluates every Vᵣ and every path alternative. The
path fraction comes from IncompletePathData and the sweep counts from
IncompletePhaseLossData. The script evaluates `tightD` at the actual
width using `deep_shapes.cap`, with residual zero at date 46. Path
alone is too expensive. The budget check below uses a comparison
simultaneously valid for every historical route.

## Relative estimate

Use the historical lane prices from [AreaBlocksCost](scripts/AreaBlocksCost.py)
and [its model](scripts/AreaBlocksModel.cpp). Call the price before
residual correction T(m,j,A,r), at age m, price j/1000, length A and
root r. At r = 0 it uses the unmarked lane. At r ≥ 2 it uses the log
chord at 8(r−1)/r on nodes 4, 6 and 8, after division by each node's
x^r. If r = 2 or 3 the weight on node 4 is (4−r)/r. Otherwise the
weight on node 6 is 4/r. Write P(q,j) for the row's historical
premium, maximized over all moment degrees, with width and date implicit.
The archived moments already include their historical scale.

For q ≥ 9 use Q = q. To charge L ≥ 9 take A = L. To charge L = 7
or 8 use A = 9. This length occurs in every such row since
gapLimit(Q,t+11) ≥ 9. Let H be the height at A and let D₀ be the
residual at (Q,t+11,H,A · 2^H). The comparison per root and old price
j ∈ {5,7,9,11} is

    P(q,price) B^d Vᵣ / 2^384
    ──────────────────────────────────────────
    P(Q,j) exp(5 D₀ / 2^H) T(m,j,A,r).

Take the maximum over roots other than 1 and over all four prices.
The old optimizing route at A is also an option at L. Its rates are
nonnegative, so this ratio bounds the change in its dot product and
the new minimum can only lower the bill. Take one maximum over all
long lengths in the row. Charge that maximum times the archived
`tail` column, which is the sum over long lengths. Charge the length
7 and 8 maxima separately against that same tail, an overestimate
since each needs only the old length 9 contribution. Skip any short
length that is explicit by the travel test.

The remaining case is q = 8, L = 7. Compare to Q = 9, A = 9 at the
same width and date. Both path and projection at load 8 are bounded
by the corresponding values at 9, checked in rationals on all allowed
cuts. In `names`, for fixed h and r ≤ h ≤ 8, the only load-dependent
factor is the falling factorial (q−r) descending h−r steps, increasing
with q. Outside that range the load-8 contribution is zero. Wave
and terminal sums preserve the order, as do the nonnegative chord
and the least grid root (the chord's nontrivial root degree is never
8 for the r ≤ 8 used here). The larger load may have additional
positive terms. Hence the same comparison works, using each load's
own premium and residual.

For the µG estimate multiply each reference row by the
[projection correction](../../tools/incomplete_projection.py) and
the [uniform prefix factor 11/8](../archive/Uniform2754ChainRimPostLagGap.md).
The table uses `tighter` for the residual, as in the original price.
There is no switch to a coarser window in the tilt. The final ceiling
in v costs less than 2^−252 per weighted premium before multiplication.
Summing even 30 copies of the largest applicable premium per row
including the 11/8 factor costs less than 3 · 10^−34 µG on these inputs.

| Contribution | Estimated µG |
|---|---:|
| L = 7 at q = 8 | 0.00011581 |
| L = 7 at q ≥ 9 | 21.28211561 |
| L = 8 | 8.37184253 |
| L ≥ 9 | 3.04358333 |
| **Total** | **32.69765727** |

This comparison spends less than 33 µG of the 114 µG spare even if
none of the old 0.05982 µG long tail is credited. The historical cut
tables were not retained. The relative comparison
above supplies the price without reconstructing those cuts. The old sides and
row prices are numerical inputs. This is an estimate under the same
historical assumptions as the forecast. Establishing the absolute
`CellCheckHat.fits` inequalities still requires the actual moment and
rate certificates, the forest charges and the revised joint targets.

## Row targets

Let c be the sum of that row's four estimated contributions in µG.
For a row with at least one area comparison use the extra allowance
100 (ceil(10^6 c) + 1) ticks of 10^−8 µG. Use zero elsewhere.
With q = i+1, t = j+1 and width 16 · 2^k, take T(i,j,k) to be the
[original cell](../../src/Uniform2754IncompleteD1Cells.lean) plus that
extra allowance, with no increase outside the served ranges. Set
G = 54113/100 µG, the old cap 50813/100 plus 33. The integer check gives

    area   3,270,039,800 ticks =  32.70039800 µG
    base  50,759,109,631 ticks = 507.59109631 µG
    total 54,029,149,431 ticks = 540.29149431 µG < G.

This verifies the numerical premise of [`Capped T G`](../../src/Uniform2754IncompleteD1InvoiceCap.lean).
The export gives the active rectangle in (q,t,k) order. Extend it by zero
to Fin 28 × Fin 44 × Fin 3. The separate `CellCheckHatAt.fits` inequality
still needs the combined bill in each nonempty cell.

## Replay

Run from the checkout root with Python 3.11 or later. The second
command writes the 56 standard lanes to `long.json` for
`generators/AreaForward/gen_all.py` and four separate short lane
inputs for `generators/AreaForward/side_gen.py`, which takes D
directly. The last command also rebuilds the reference prices with
clang++ and checks the two [input hashes](../../data/README.md#incomplete-area-blocks).
The CSV files are generated inputs outside git.

```
python3 -I -B docs/reduction/scripts/D1Schedule2752.py
python3 -I -B docs/reduction/scripts/D1Schedule2752.py --export schedule
python3 -I -B docs/reduction/scripts/D1Schedule2752.py --forecast stage_moments.csv pack_join_incomp.csv --targets targets.csv
```

The digests cover decimal triples (L, tag, N) in schedule order,
rows (L, V₀, …, V₂₈) and quadruples (q, t, L, v_path) in increasing
order. Fields have single spaces between them and a newline after
every record. The final digest uses (q, t, k, extra ticks, T) in
increasing order over 2,025 cells.

```
lanes 60 sweeps 1464 peak 33294330888914826588800
caps a01d83ffdc87e75b9dd611d1df63bfe229144e4482b71bec6e443196bec395b1
coordinates 3a1b55550666dda0d4add56664b59527fc53729c0e981720a6056a0fc381ac94
path dots 7504 largest (28, 20, 7, 15900529310656133135822040524328691364288691221907)
words 3cf7d374c656a2089917e21dc4473f1e1dfe8468391abd16ac3acf0887dc3975
eligible cuts, projections above one: 2500 190
Forecast µG (7 at q=8, remaining 7, 8, longer) 0.00011581 21.28211561 8.37184253 3.04358333
Total µG 32.69765727
area ticks 3270039800 joint ticks 54029149431 rows 0c94a9ad79ed8f377f26e3e5a6f139c9e8fdf187d1cb85f25f5dae9bef531a61
```
