# RP-2. One price test per LateWeighted mask group

The bank-zero pilot evaluates the exact price
against the unchanged budget at every stop
or close node. This duplicates price
calculation when several nodes have the same
mask multiset. A grouped checker can retain
exactly the same acceptance condition.

Fix a date t and mode last. Generate each
reachable node using the existing walk test.
For each node, take its masks as the active
list followed by the retired list. Sort that
list and retain the node's budget in units
of price. The unit budget is its original
right-hand side divided by the positive
price factor using natural division.
The original Node.fits is equivalent to
the integer price being at most this budget.

Within one group of equal sorted lists,
price_perm gives the same original price
for every node. The minimum of the group
budgets is a budget for every member. A
price passes every member precisely when
it passes this minimum. One direction is
transitivity. In the other direction the
minimum of a finite nonempty natural list
is attained at a member. The group stores
that minimum and evaluates quickPrice once
using the unchanged checked moment cache.
The coverage proof must relate every
original stop and close node to the
computed group, including a partial final
date. The existing walks_eq and full
membership argument give the underlying
walk coverage.

Keep distinct date/mode parameters in the
group key. Keep zeros in the sorted list
unless the price equivalence for removing
them is proved, including the empty-list
branch. The internal canonical moment
key alone does not supply that equivalence.
Grouping directly by list equality avoids
a key collision assumption. If using the
radix-16 numeric key for sort order, either
prove the mask range and unique decoding
or check equality of the lists inside each
candidate bucket.

The grouping depends only on the existing
walk and credit formulas. It needs no
additional price data. The same affine
terminal choice can check each group if
the exact value and its minimum budget are
already available. A kernel comparison
would need to price the grouping itself
as well as the avoided evaluations.
This is an exact rewrite of the original
inequality, with zero change to the claim
and no independent packed-size credit
beyond removing the old price trees.
