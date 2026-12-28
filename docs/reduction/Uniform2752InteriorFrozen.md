# Fixed exit bands for the interior coverage bound

**Conditional paper bound.** This calculation uses the physical comparison
in [Interior](Uniform2754WorkerThreeInterior.md) and the grouped inequalities
in [Fold](Uniform2754WorkerThreeInteriorFold.md). It requires the revised
allocation allowing J up to about 2,503.5 µG. The older 2,135.5 µG
allocation would need a different plan. The computation uses exact
integer and rational arithmetic in Python. The Lean comparison and kernel
runtime remain open.

## What to freeze

One common upper limit q for all paths fails. At width 16, load 22,
other branch, first date 7, that one group costs 1,268,568,037,738
ticks (over 1.2 million µG) before spill. For the same group the five
limits 1, 2, 4, 8, 22 cost 21,056,880 ticks.

Use a fixed partition for each group (width u, load q, branch, first
date j). In each band freeze **both** the prices and the pair of exit
tests. The block, incoming flag and compulsory or free mode remain
matrix indices. There is no additional lane for a possible actual
exit count or for a price correction. Multiple bands still cost
multiple matrix evaluations.

The minimum within the evaluated menu at **2,503.5 µG** is
**9,284 bands** over 3,825 groups. The price is **2,624,867,545 ticks**
(2,503.268762 µG rounded up), including 3,752,528 spill ticks.
This is 44.0% of Fold's 21,114 cases. That ratio counts cases only.
Block costs can differ and it is not a runtime measurement.

| Bands in a group | Groups |
|---:|---:|
| 1 | 1,140 |
| 2 | 1,141 |
| 3 | 879 |
| 4 | 133 |
| 5 | 499 |
| 6 | 33 |

With a hard maximum of four bands per group the least expensive
evaluated choices sum to 2,850.85 µG. With five the corresponding
price is 2,211.60 µG. A few groups with six bands let the optimizer
coarsen others. For a larger rounding margin the same search gives
the following choices.

| Budget in µG | Bands | Total ticks |
|---:|---:|---:|
| 2,503.5 | 9,284 | 2,624,867,545 |
| 2,503 | 9,285 | 2,624,565,094 |
| 2,460 | 9,444 | 2,579,323,956 |
| 2,400 | 9,704 | 2,516,516,996 |
| 2,350 | 9,970 | 2,464,090,991 |
| 2,250 | 10,758 | 2,359,215,616 |

The default plan's SHA-256 digest is
`9070df1370013a386b9fe05390f5eeda70421cee6c66894e092f8cf212b7ffe6`.
Any further upward rounding in a different checker must fit within
the chosen budget.

## Why the upper bound holds

Choose the partition before evaluating the group's probability. Use
the same permanent count restrictions as [Interior §2](Uniform2754WorkerThreeInterior.md#2-positive-schedules)
and charge spill once per (u,q). For a retained schedule write d_b
for exits in block b and let

    D = max over b = 0,…,8 of (d_b − 2·[u=16 and b=0])₊.

Each helper label has at most one run per block, so D ≤ q. Use
the first endpoint e with D ≤ e. The initial band includes D = 0.
For a later band with preceding endpoint p, the condition is p < D ≤ e.
Every schedule in a fixed representation lies in exactly one band.
The triple and other branch partitions may differ because the original
positive sum already separates the two representations. In particular,
no common event is discarded because different groups use different
prices.

For b < 9 the high cap is e plus the block-zero adjustment above.
The low cap is p plus that adjustment when a predecessor exists.
Both caps are unrestricted in blocks 9 and 10. Use Fold's
`P.rates(u,q,e,j,triple,cover_price=price)` throughout the band.
In particular use the **high** cap in the first-marker deduction
`max(0, early−c, late−(c−hi)₊)`, even on unmarked transitions.

The only needed input to the exit allowances is an upper bound on
the number of exits in each relevant block. Each such number is at
most e, plus the stated allowance in the first block. This pays the
ordinary site allowances, including the extra two at dates 11–14
for width 16, and the three exit allowances at the guard. At the
first marker at least (c−hi)₊ entering centers survive the block.
The incoming flags, donor bounds and tariffs are evaluated afresh
with this upper bound throughout. No monotonicity of the optimized
donor vectors as e changes is required. All rank and mask restrictions
and the grouped center and tail bounds remain those of Fold.

For exact paths keep V for all high-cap continuations and E for
those with at least one low-cap violation. Start with (guard,0).
A permitted transition of weight w and suffix (v,a) contributes
(wv,wv) on a violation and (wv,wa) otherwise. In the initial band
mark every transition, so V alone suffices there. For later bands
an induction on the suffix gives the required indicator at entry.
Apply this argument before replacing any two continuations by their
maximum. The grouped updates, maxima and upward ceilings are monotone
in the nonnegative entries. Thus each group's sum of E bounds the
physical contribution. No subtraction of rounded quantities occurs.

## Choosing and verifying a plan

The [driver](scripts/Uniform2752InteriorFrozen.py) tries the following
lists of interior endpoints in order. Delete entries ≥ q and append q.

| Index | Interior endpoints |
|---:|---|
| 0 | none |
| 1 | 4 |
| 2 | 2, 6 |
| 3 | 1, 3, 7 |
| 4 | 1, 2, 4, 8 |
| 5 | 1, 2, 3, 6, 12 |

After a candidate costs at most 16,000 ticks the search for that
group stops. For each band with Fold numerator x use
`ceil(weight · x / (u^q · W.ROUND))` ticks. Round up the weighted spill separately for
each pair. There are 2²⁰ ticks per µG.

The optimization minimizes total band count within these evaluated
menus, breaking ties by total ticks. It does not claim an optimum
over arbitrary partitions. For a nonnegative penalty λ per band,
let m_g be the minimum of x + λn in group g, where x is its cost
in ticks and n its number of bands. Independent minimizers at
a penalty with feasible cost supply a band limit N. Write B for
the tick budget after spill. Any solution within both limits has

    Σ_g (x_g + λn_g − m_g) ≤ B + λN − Σ_g m_g.

Every summand is nonnegative. This permits pruning partial sums above
the right side and keeping only the smallest excess for each partial
band count. The final choice is exact for the listed search space.
The same logic also handles menus with repeated lengths after clipping
at q. Optimality is unnecessary for verifying a particular plan. A checker
only needs to validate the partition and recompute its selected bands.

From the repository root, run the following with Python 3.11 or newer.
The shards are independent and can also run sequentially.

```sh
driver=docs/reduction/scripts/Uniform2752InteriorFrozen.py
work=$(mktemp -d)
for i in 0 1 2 3; do
    python3 -IB "$driver" --shard "$i" > "$work/search$i" &
done
wait
python3 -IB "$driver" --combine "$work"/search? > "$work/plan"
tail -3 "$work/plan"
python3 -IB "$driver" --plan "$work/plan" > "$work/replay"
python3 -IB "$driver" --plan "$work/plan" --combine "$work/replay" | tail -3
```

The combiner checks key coverage and trusts the arithmetic in the
logs. The replay computes only the selected bands. The plan digest
covers the ASCII menu digits without whitespace, in the driver's
`groups()` order. The plan file starts with the word `Plan` followed by these digits.
Change `--budget` in the combine steps to select a different whole-tick
budget without rerunning the search.
