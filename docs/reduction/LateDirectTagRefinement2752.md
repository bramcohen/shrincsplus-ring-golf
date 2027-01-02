# RP-2. Monotone refinement of the tag envelope

The maximal-tag directory gives a starting partition for the
LateDirect certificate. If its root sum exceeds the installed
numerator, splitting rectangular tag groups can only improve
the least bounds for the refined directory.

## Rectangles at fixed counts

Fix a degree and width. At each page, mode, age and count
tuple, partition each tag coordinate into consecutive integer
intervals. A group is the product of three intervals. The map
`top` rounds each tag up to the top of its own interval and
leaves the counts, mode and age unchanged. It is extensive,
idempotent and order-preserving in the tag coordinates. Pool
states can use the identity map. A constrained directory uses
this construction on a larger tag domain if needed. Every
representative visited by the checker must be present.

A refinement splits some intervals. Its top map `fineTop`
satisfies `fineTop s ≤Tags coarseTop s` on every count fibre.
Use the identity map on the exact root rows in both versions.
There is no comparison across unequal counts or z.

## Least checked pages

Let `step_b Q` denote the installed advance from next page `Q`,
with the exact invoice for the current page. If rounding to an
extra grid, round the result outward by the same monotone map
in both versions, independent of the tags in a count fibre.
Write `F_b` for the resulting map. It is monotone pointwise
in `Q` by nonnegative continuation weights and the installed
monotone rounding. It sends ordered next pages to ordered
current pages by `LateDirectTagStep.ordered` and the installed
`book_ordered`. Pool rows satisfy the same pointwise
monotonicity and have no tag comparison.

Define the least pages for a chosen top map by backward
recursion from the zero page:

```
U_end s = 0
U_b s = F_b(U_(b+1))(top_b s)
```

The idempotence of the top map gives one value for every group.
These are the least group-constant bounds passing the
representative row checks on that grid. Indeed, let `V` be any
group-constant passing valuation. At a representative, the
row check gives `F_b(V_(b+1)) ≤ V_b` there. This statement
includes the grid rounding when `V_b` lies on that grid. By
backward induction and pointwise monotonicity,
`F_b(U_(b+1)) ≤ F_b(V_(b+1))`. Evaluate at the representative
of `s` and use group constancy to obtain `U_b s ≤ V_b s`.

Each least page is ordered. The zero page is ordered. Applying
`F_b` to an ordered page produces an ordered page, and
precomposing with `top_b` preserves that order on each count
fibre. This argument concerns the computed least pages.
Acceptance of a supplied envelope still uses the original
true-page order and the checked representative rows.

## Refinement inequality

Write `L` for the least pages of the refinement and `U` for
the coarse least pages. Both start at zero. If `L_(b+1) ≤ U_(b+1)`
pointwise, then

```
L_b s = F_b(L_(b+1))(fineTop_b s)
      ≤ F_b(U_(b+1))(fineTop_b s)
      ≤ F_b(U_(b+1))(coarseTop_b s)
      = U_b s.
```

The first comparison uses the pointwise induction hypothesis.
The second uses the order of `F_b(U_(b+1))` at the fixed
counts and the ordered pair of representatives. The same
argument covers a root with identity top and any shared
suffix where the transition and invoice agree. Nonnegative
original root weights then give a weakly smaller numerator
bound at every degree and width. A coarse least bound that
passes the original cap therefore stays feasible after any
such refinement. A failed bound gives no infeasibility
claim for the refined directory.

The argument compares conceptual full pages. A sparse
implementation needs closure for its representative rows
and `Matches` for each original successor used by those
rows. This permits different sparse directories in the two
checks without making unstored cells premises. It also
keeps the common-grid requirement explicit. The theorem
gives no bound on the number of splits needed to pass or
on the encoded size and kernel cost of the resulting proof.
