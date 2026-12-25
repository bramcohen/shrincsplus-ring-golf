# Padding after deleting a departing owner

**Paper result, unrefereed.** This handles the count
comparison in [Release §4](Uniform2754WorkerThreeRelease.md)
and [Entrants §4](Uniform2754WorkerThreeEntrants.md) once
the remaining experiment has an ordinary abstract price.
A centered departure at clipped entry count 16 can leave
only 15 centers. Row 16 of the smaller table still gives
an upper bound.

## 1. Couple the abstract helpers

Fix the target, rank comparisons, active days and paid
mask. Use the ordinary block with no forbidden day.
For one helper choose a fresh uniform integer u in
0,…,2047 on each day. The following realization gives
the [ordinary rule](../../src/Uniform2754HighSourceOrderedEventOrdBellmanTable.lean#L14-L34).

| Starting status | u | Hit | Next status |
|---|---|---|---|
| Center | 0,…,1023 | Yes | Off |
| Center | 1024,…,2047 | Passing rank | Center |
| Off, active | 0,1 | Yes | Off |
| Off, active | 1024 | No | Center |
| Off, active | Other | No | Off |
| Off, inactive | All | No | Off |

Order the statuses by Off ≤ Center and use the same u
and rank in both processes. For every u, raising the
initial status preserves every hit and every center at
the next date. Induction therefore gives inclusion of
the hit masks and center sets throughout the block.
We may also insert additional helpers with independent
draws. Neither inclusion is affected.

Let a required day pay one on a hit and f_d otherwise,
with 0≤f_d≤1. A paid day contributes one. Multiply
the day factors and apply a nonnegative increasing
continuation v at the clipped exit count, possibly with
a fixed shift before clipping. This is the ordinary
[group payment](../../src/Uniform2754HighSourceOrderedEventOrdMultiPayout.lean#L12-L20).
Both factors increase under the coupling. Any common
nonnegative sum of such terms also increases. In
particular each single warm payment may delete its own
day and shift the count by two. Keep all fees and
coefficients fixed during the comparison.

This proof works for every fixed list of rank patterns,
using the same patterns for corresponding helpers. To
compare rows indexed only by counts, use the common
exchangeable law of the helper words on the two sides,
with the smaller list the relevant marginal of the
larger. The usual independent uniform words have this
property. No independence of digits within a word is
needed. The target word can be averaged last.

## 2. Residual indices

Suppose the full load is q with c actual centers at entry.
Remove k owners losing a hit, of whom e started on center.
In Entrants, 0≤k≤4 and e is zero or one. Set Q=q−k. Other
removed helpers, such as the selected cold partners, start
off center. The remaining count n therefore satisfies

    c−e ≤ n ≤ Q.

Suppose the remaining price has the abstract form of §1
on n helpers with c−e centers. The following choice of
row in a table of capacity Q is sufficient.

| Original entry | Row index | Center slots | Off slots |
|---|---:|---:|---:|
| c<16 | c−e | c−e | Q−(c−e) |
| c≥16 | 16 | Q | 0 |

In the first case add Q−n off-center helpers. In the
second case promote the n−(c−e) off-center helpers and
add Q−n more centered helpers. Both comparisons follow
from §1. When Q<16 the last row is a copy of the
all-centered row at Q. In particular for c=16 and e=1
the true residual count need only be 15. The argument
does not round this physical count up by definition.

The original q remains available as an upper bound
on c in the coefficient for choosing one of the
initially centered labels. Changing the population in
the residual table does not change this coefficient.

## 3. Relation to the existing price definitions

The [ordinary padded row](../../src/Uniform2754HighSourceOrderedEventOrdWindowData.lean#L26-L46)
allows q−max(c,m) off-center slots with c centered. For
a fixed c<16, the hypothesis n−c≤q−max(c,m) is exactly
the number comparison needed for insertion of off-center
helpers. This is the case treated by
[away_increasing](../../src/Uniform2754HighSourceOrderedEventOrdWindowMonotone.lean#L25-L46)
and [WindowRow.padding](../../src/Uniform2754HighSourceOrderedEventOrdWindowPadding.lean#L15-L30).

At overflow, [Plan.price](../../src/Uniform2754HighSourceOrderedEventOrdLinkPlan.lean#L32-L38)
uses its full capacity on center. In §2 apply that
convention at capacity Q. The comparison from 15 residual
centers to the all-centered row uses the status coupling
in addition to inserting slots. Related list comparisons
are [extend_many](../../src/Uniform2754HighSourceOrderedEventOrdOverflowExtend.lean#L30-L44)
and [force_all](../../src/Uniform2754HighSourceOrderedEventOrdOverflowForce.lean#L23-L36).
The count argument here is at the level of the ideal
abstract price.

## 4. Check and scope

Run from `docs/reduction` with Python 3.11 or later.

```sh
python3 -IB scripts/Uniform2754WorkerThreePadding.py
```

The [check](scripts/Uniform2754WorkerThreePadding.py)
verifies both marginal laws and both inclusions on
24,576 coupled atoms. Through q=29 it checks 65,960
ordinary slot choices and 35,930 residual choices, of
which 3,550 have original overflow and 340 have exactly
15 remaining centers at that overflow.

This argument starts **after** the physical comparison
for the remaining helpers. It does not show that a
selected physical history has the ordinary helper law.
It also leaves the identification and rounding of
computed matrices separate. In a block with a forbidden
hit, adding a helper can decrease the required payoff.
The coupling here gives no padding rule for such a block.
