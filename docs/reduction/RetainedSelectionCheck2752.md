# Exact check of the ordinary selection rows (`2,752`)

`src/Uniform2752RetainedSelection.lean` states the goal
`Retained.Recorded.Selection e j b s`. It is a set of four inequalities per
row: `total`, `direct`, `other` and `marked`, where `marked` ranges over every
count vector `k` with `1 ≤ Σk ≤ 4`, 494 of them. The rows are:

* the nine endpoints `e ∈ {1,2,3,4,5,8,13,20,33}`;
* `j < 36`, with `supported 1 j b`, i.e. `b = true → 4 ≤ j`;
* `j < s < 36`.

That makes 10,134 rows.

[RetainedSelection2752.py](scripts/RetainedSelection2752.py) checks every
row exactly, in integers and `Fraction`. It transliterates the Lean
definitions: `Wave.coverage 29 cap29 Q29.u Q29.d`, `polynomial` (`split`,
`leaf`, `choose`, `small`, `onto` and `resolve`, with its merge sort),
`Later.charge` (`keys`, `num`, `coeff`, `peak`, `capacity` and `ways`),
`askY`, `quoted`, `donor`, `dated` and `Raw.fee` of `rates e j b`. Every table
is parsed from the Lean sources in `src/`, and no other script is imported.
As a consistency check, the coverage list it computes takes exactly the
eleven values that `threshold_dates` proves.

## Result

All 10,134 rows pass, with no failure. The least relative room, rhs/lhs − 1:

| Inequality | Least room | At (e, j, b, s) |
|---|---:|---|
| `total` | 2.3e-30 | (33, 20, true, 33) |
| `direct` | 3.5e-12 | (2, 7, true, 31) |
| `other` | 1.6e-11 | (1, 2, false, 11) |
| `marked` | 4.5e-9 | (8, 0, false, 7), k = 2 in class 6 |

The least absolute room of `marked` is 2.9e-16, at (2, 32, true, 33) with
k = (2,0,0,0,0,0,1,1).

So every inequality holds, but only by the rounding of its prices.
`total` is the exact sum rounded up on the 2^-88 grid. A proof therefore
has to evaluate the exact charge. A majorant such as the grouped column
bound of `rational_column` / `marked_cost` would lose more than this room.

## Cost of a direct kernel check

The exact `marked` evaluation is the sum, over each key `K ≥ k`, of
`ways · num_K · Π Y^K`. Per row this takes:

* 494 count vectors;
* 398 to 429 keys per coverage value;
* at most 15 nonzero sub-vectors per key.

In all, `marked` comes to 3.6 × 10^7 (row, k, key) products of 100- to
400-bit numbers, and `total` to 4.1 × 10^6 more. Rows do not repeat:
there are 10,126 distinct (s, quotes, fee). The kernel time of that has not
been measured. A one-row probe should come before the choice of module
split, and before any paper reduction of `marked`.

## Lean check

[RetainedSelectionTables2752.py](scripts/RetainedSelectionTables2752.py) writes
the eleven modules `Uniform2752RetainedSelectionTab<c>`. Run without
arguments, it checks them instead. Each module holds the literal of
`SelCheck.table (polynomial TK 29 c)` and proves that equality by
`decide +kernel`.

`Uniform2752RetainedSelectionCheck` bounds `column` by the term list
(`Later.majorant`), so the four Selection inequalities follow from natural
number comparisons over the table (`selection_of`). `Uniform2752RetainedSelectionRows<e>`
checks every row of one endpoint, and `Uniform2752RetainedSelectionAll`
assembles `selection_all`. Everything is exact: the only scale is the
`2^144` common denominator.
