# RP-2. Reuse exact low subtotals for equal destinations

The multiset key in `LateDirectRepeatCoefficients2752` reuses
coefficient generation. At each grade it can also reuse the
entire dot product for rows with identical destinations.

## Grade key and correctness

Fix degree n, block b ≥ 1, width, deck and the next page.
In a source row with count k, group the low sum by
`j = k + e + l`. The supported range is
`k ≤ j ≤ min(10,n−x)`. As in the earlier coefficient notes,
combine terms over e and combine channels with equal raised
tags. Then each grade contribution has the form

```
Σ_(o,t,s) W_(j,i,k,H)(o,t,s) · next(n,b,Q,age,w,j)(o,t,s)
```

Here `H` is the multiset of normalized rates, `t` ranges
over the two raised tags and `s ≤ j`. The weights agree
at equal `(j,i,k,H)` by the normalized schedule proof
and the fixed deck. The coefficient calculation may keep
the count of ordinary rates separate from the other pair
types even when a particular pair agrees numerically.

The destination window always starts with `(s,j−s)` and
its first tag is t. The following descriptor supplies
the destination age, remaining counts and remaining tags.

| Depth | Descriptor |
| --- | --- |
| 1 | `(1, min(n−j, up4(x + (z if age = 1 else y))))` |
| 2 | `(2, x, min(n−j−x, up4(z)), tx)` |
| 3 | `(3, x, r, tx, ty if r > 0 else 0)`, where `r = min(y,n−j−x)` |

The omitted last two tags at depth one and last tag at
depth two are zero. Depth is determined by the installed
guard. These formulas are `shift` and `move` with their
shared destination fields removed. The pool case of
`next` is absent since `s ≤ j ≤ 10`. Thus equal
descriptors at equal `(j,i,k,H)` give the same destination
at every dot position. Equality holds for any next page,
including a page that reads a representative at the
destination. It needs no numeric equation between distinct
page values. Each such subtotal can be computed once and
added to every row sharing its grade key. High terms and
invoices keep their existing separate checks.

## Structural count

The previous shaped lattice gives the counts below. The
second pair of columns keeps just the maximal tag vector
on every fixed count tuple, with forced zero tags kept at
zero. This directory is conditional on the old numerator.
The counts concern low value products before zero pruning.

| Directory | Row-by-row | Shared grade keys |
| --- | ---: | ---: |
| n = 28, one suffix page, every tag | 4,322,928 | 2,131,680 |
| n = 28, one suffix page, maximal tags | 965,664 | 853,840 |
| n = 28, one page-one width, every tag | 173,184 | 91,072 |
| n = 28, one page-one width, maximal tags | 86,592 | 86,592 |
| n = 7,…,28, all non-opening pages and widths, every tag | 563,011,376 | 271,672,640 |
| n = 7,…,28, all non-opening pages and widths, maximal tags | 118,086,424 | 99,552,152 |

To reproduce the structural count, enumerate the fine rows
of the earlier lattice directory, including both input
bits. For each admissible j insert `(j,i,k,H,descriptor)`
into a finite set for that degree and page kind. Its
weight is `4*(j+1)`. Sum the weights over keys after
deduplication and over generated entries before
deduplication. The complete count uses eight shared
nonterminal suffix pages and three page-one widths per
degree. It excludes the unchanged root computation,
lookup and accumulation work, coefficient construction,
terminal rows, and high contributions.

Processing one coefficient group at a time allows one
vector, its current grade subtotals and one accumulator
per row in that group. A checker can discard the grade
subtotals before computing the next grade. The count gives
neither a packed source saving nor a time estimate. It
addresses arithmetic beyond the prior coefficient cache
and is an alternative to counting a separate packed dot
for every row at these same grades.
