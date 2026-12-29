# Fixed exit bands for the interior coverage bound

**Conditional paper bound.** This calculation uses the physical comparison
in [Interior](Uniform2754WorkerThreeInterior.md) and the grouped inequalities
in [Fold](Uniform2754WorkerThreeInteriorFold.md). It requires the revised
allocation allowing J up to about 2,503.5 µG. The older 2,135.5 µG
allocation would need a different plan. The computation uses exact
integer and rational arithmetic in Python. The Lean comparison and kernel
runtime remain open.

The [selected grid schedule](#selected-schedule-with-208-sieve-evaluations)
uses 9,704 bands to keep the number of sieve evaluations at 208.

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

## Selected schedule with 208 sieve evaluations

The selected schedule uses **9,704 bands**. Generate the plan at a
budget of 2,400 µG using the original unrounded rates. Keep that plan
fixed for the grid replay. The resulting bound on J is **2,530,580,843
ticks**, or **2,413.349956 µG** rounded up. This leaves 89.950044 µG
under a cap of 2,503.3 µG, conditional on the same coverage argument
as above. The integer calculation in Python does not certify Lean
runtime.

For each load q put M = 2q+4. Use the following offsets d. The
endpoints are q+d in increasing order, followed by M. Ranges in
the table include both ends.

| q | d |
|---|---|
| 4–7 | none |
| 8 | 8, 11 |
| 9 | 7, 9, 12 |
| 10 | 6, 7, 12 |
| 11 | 5, 6, 7, 10 |
| 12–13 | 4–7, 9, q+1 |
| 14 | 3–7, 10, 16 |
| 15 | 3–7, 9, 10, 17 |
| 16 | 3–7, 9, 12 |
| 17–18 | 2–9, 12 |
| 19, 23 | 1–10, 12 |
| 20–21 | 1–10, 32−q, q+1 |
| 22, 24, 25 | 1–7, 9–11, 16 |
| 26–27 | 2–7, 9–11, 16, q+3 |
| 28 | 2–7, 9, 11, 16, 31 |

The first interval begins at zero. Each interval includes its upper
endpoint and the following interval starts one unit later. Check that
every rate used on the nontriple branch lies in [0,M]. Keep the
triple formula unchanged. For each endpoint evaluate the original
sieve once. Also evaluate these eight pairs of load and rate

    (14,22), (20,20), (22,22), (24,39), (26,27), (27,55), (28,38), (28,43).

Within each interval take the maximum of the sampled entries
coordinate by coordinate, for all three first-date classes and
seven outgoing charges, **before** applying mix. This gives 200
intervals and 208 evaluations. An exhaustive check agrees with the
maximum over every integer in each interval. The eight extra samples
account for the drops at the upper endpoints.

For the proof it suffices to include each upper endpoint R. As in
[Interior §3](Uniform2754WorkerThreeInterior.md), choose the legal
marker count k′ at R before naming outgoing heads. For this fixed
choice the only dependence on the rate r is the product of
max(0,r−l) over l from zero through m+k′−1. Its value at R dominates
its value at every r in the interval. The remaining level ratios
are independent of r. Nonnegative sums, maxima, ceilings and the
positive linear map mix preserve the comparison. This argument also
covers an empty product or a zero factor. The computed sieve may
choose different marker counts at two rates and need not be monotone.
The check of all interval maxima is a reproducibility test. It is
unnecessary in the kernel.

| Bands | Original ticks | Grid increase | Grid ticks | Grid µG rounded up |
|---:|---:|---:|---:|---:|
| 9,284 | 2,624,867,545 | 18,989,897 | 2,643,857,442 | 2,521.378939 |
| 9,349 | 2,605,657,693 | 18,435,238 | 2,624,092,931 | 2,502.530033 |
| 9,704 | 2,516,516,996 | 14,063,847 | 2,530,580,843 | 2,413.349956 |

The 9,349-band plan uses an original search budget of 2,605,711,360
ticks. The menu choices are inputs. Optimality is unnecessary.

Use [Grid](scripts/Uniform2752InteriorGrid.py) with the four original
search shards from the preceding recipe. The plan digit string has
SHA-256 `2e5be4c6dac16eb66b9ca0ffd425c146cedb6de1fb97470d6ff82ff4425ed159`.
The table has one line per interval giving q, both inclusive bounds
and the 21 integers in first-date order. Its SHA-256 is
`a737b639c491762688706cd2ee287db70f1b1589a1dc80d04d2f508cea747bcd`.

```sh
driver=docs/reduction/scripts/Uniform2752InteriorFrozen.py
grid=docs/reduction/scripts/Uniform2752InteriorGrid.py
python3 -IB "$driver" --combine "$work"/search? --budget 2516582400 > "$work/plan2400"
python3 -IB "$grid" --build-grid > "$work/table"
python3 -IB "$grid" --check-grid
for i in 0 1 2 3; do
    python3 -IB "$grid" --plan "$work/plan2400" --shard "$i" > "$work/grid$i" &
done
wait
python3 -IB "$grid" --plan "$work/plan2400" --combine "$work"/grid? --budget 2624900300 | tail -3
```

The last budget is the integer floor of 2,503.3 µG in ticks.
Each independent replay process recomputes the small tables for its
loads. A shared implementation can build the tables once.

The alternative `--simple` menu uses the sorted distinct values of
min(M, q+d) for d in {3, 4, 5, 6, 7, 9, 12, q+4}. Its 193 endpoints
and six extra pairs (13,23), (14,22), (18,20), (25,27), (28,30),
(28,38) give 2,565,737,624 ticks on the 9,704-band plan. The
`--endpoint-only` flag omits the extra samples in either menu.

## Candidate for a faster check

The band search alone leaves too much matrix work. The following
alternative moves the word-law contraction into shared tables. It
retains the selected prices. A [prototype](scripts/Uniform2752InteriorSlab.py)
checks the algebra on four cases. The cost in the Lean kernel is
unmeasured. The full-file SHA-256 of the default plan, including
the summary lines and final newline, is
`c656bebb8824d89a9663cc490a4a0973c6d2807ee51add2de982cb183aae7e6a`.
The separate digit digest above ignores report formatting.

### One polynomial per block type and exit interval

Keep Fold's flag transitions. Denote the mandatory arrival indicator
by f, the extra count by m, and the incoming and outgoing counts by
c and h. The number of runs is c+m+f. Drop a term whenever this
exceeds q. This is valid on the retained schedules **before** taking
any grouped upper bounds. A label cannot make a second run in the
same block. All other terms retain their original weights, so this
also only decreases the positive numerical bound. Apply this test to
the actual counts before grouping. The prototype compares against
the original bound including the extra terms.

For the small-count terms take K from Fold, c < K, m < 5. Fix book,
day support, forced day or none, and both exit tests. Also fix

    A = min(q, K−1 + 4·[support nonempty] + f).

Clip both caps at A. The absence of a predecessor means a single
tag, interpreted as marked. For nonempty support write U = 32,

    x = max(sites) − AU,    y_d = sites[d] − AU.

These are nonnegative for each supported d since a supported site
has numerator at least qU. For empty support only m = 0 occurs.
All the word laws now depend solely on the fixed indices. In
[Words](scripts/Uniform2754WorkerThreeInteriorWords.py) the variable
part for a forced day is

    ∏_{i=0}^{m−1} (x + (A−c−i)U).

Without a forced day, m = 0 uses a constant. For positive m the term
with distinguished day d has variable part

    (y_d + (A−c)U) ∏_{i=1}^{m−1} (x + (A−c−i)U).

All factors have nonnegative coefficients since c+m+f ≤ A.
Keep the same integer scales and exact mask counts. Sum coefficients
with the same output indices (mask, tag, c, h) **before** evaluation.
The basis has at most five elements for a forced day (powers 0–4)
and twenty for an ordinary block (powers 0–3 and their products
with one y_d). It works for all j, branches, flags and loads sharing
those fixed indices. In particular, A = 7 or 8 for ordinary or
forced blocks from block two whenever q ≥ 8.

Pack each coefficient table into a natural, one 800-bit digit per
output with mask as the outer index. Evaluate by scalar multiples
and additions. For a carry check one can retain Fold's bound on the
sum over all 16 masks for each (c,h) at 2^431−1 before slot charges.
It also follows from the word-law bound. At each m the unrounded
sum is at most R.MASS times 2^m/m! since the four sites are each
below BU and each arrival costs 2B. Distinguishing one day gives
the same bound by its factor 1/m. Rounding the laws adds at most
16·4·R.DEN·B^4 per m. Summing m = 0,…,4 gives less than 2^431.
The nonnegative expansion makes this a bound on partial evaluations
as well. With each ordinary fee checked below 2^90 the four slots
use less than 2^(431+360) per digit. The bit width includes room
for the multiplication even before the mask sum is reduced.

### Fold four mask bits

For each bit from high to low split the packed value into equal
halves L and H. At the required first slot use COST·H. At a free
slot use COST·(L+H). Otherwise use

    COST·L + Σ_n fee.excluding(n) · (H AND lanes[n]).

The disjoint precomputed masks select c = n before the first slot
and h = n afterwards. Their union covers every digit in H.
Induction on the four bits gives precisely the original weighted
mask sum. Extract the quiet mask before folding and multiply by
COST^4. Its only possible set bit is the first slot, so a free
slot cannot change its cost. Subtract this contribution digitwise
to get the other continuation. Every digit dominates its quiet
part, so the packed subtraction never borrows. In blocks 9 and 10
use the full value with no second flag.

For the remaining terms retain Fold's tail grouping. Write
c′ = min(c,K), p = max(sites). Expand the price power

    (p−c′U)^m = Σ_r binom(m,r) (p−qU)^r ((q−c′)U)^(m−r).

Nonempty support gives p ≥ qU and c′ ≤ c ≤ q. Empty support again
has only the constant. Incorporate the grouped scale factors into
the coefficients, packing (tag, c′, min(h,K_next)) in 544-bit
digits. The raw denominator scale F.MASS is below 2^453. Summing
over h at fixed c,m before rescaling costs at most
F.MASS·2^m/m! by the binomial run probabilities. Even the loose
factor 16^18 for rescaling, times 29 incoming counts and a sum of
less than eight over m, fits 544 bits. Extract the digits before
applying Fold's four-slot fee cap. This leaves at most 15 scalar
powers per evaluation.

### Counts for costing

For the default plan, before deduplicating equal numeric inputs,
the structural counts are as follows.

| Item | Total | Per band |
|---|---:|---:|
| Ordinary packed evaluations | 334,224 | 36 |
| Forced packed evaluations | 126,902 | 13.67 |
| Mask folds including free variants | 1,132,353 | 121.97 |
| Tail evaluations | 461,126 | 49.67 |

There are 792 distinct small-count templates over the whole plan,
461, 187, 99 and 45 by book. Book zero has no supported arrivals and
needs only the constant. The tail has 3,957 templates (504, 1,416,
1,469 and 568). For live memory, process related bands together
and release tables after their last use. From block two the plain
packed word is at most 16·2·4·8·800 bits, or half that for an
initial band. Forced days use up to nine h values. The four masks
work on halves of geometrically decreasing size. Blocks zero and
one have larger count ranges. A timing test should include those
and the cost of building the templates.

Run the prototype with the plan file as its only argument to obtain
counts. With no argument it checks 486 combinations of flag, free
and forced mode in (16,22,other,7,1), (16,22,other,11,4),
(16,28,triple,27,28) and (16,5,other,3,5). For each combination
it checks the packed small-count entries against Fold, the mask
fold against direct splitting, and the tail against its original
upper bound. This validates examples. The full price above was
replayed with the original Fold arithmetic.

This change leaves transport, the first sieve and the continuation
advance in place. One independent transport saving uses nonnegative
donor coordinates. Concatenate the eight coefficients of each lag
along every allowed path through lag 13. Delete any vector dominated
coordinatewise by another. The maximum of the resulting dot products
is unchanged. The ordinary list goes from 176 to 48 vectors, the
guard from 1,246 to 130 including the initial alternatives. At lags
14–19 the separate maxima need only 7, 6, 5, 4, 3 and 2 vectors.
These lists are shared across the entire calculation.
