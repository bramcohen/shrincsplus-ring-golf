# The packed menu reader for the two-wide Walk

Use [the front recurrence](RetainFrontBridge2752.md) and
[the rear recurrence](RetainRearBridge2752.md) to supply the rows
of [WarmSource2752](../../src/WarmSource2752.lean). This applies to
the unshifted front, with its owner at the first set bit (default
three), and the rear with width parameter two. The cap word can
be arbitrary until substituting the original ledger rows.

## Estimate

The [slot check](scripts/RetainWarmLink2752.py) finds agreement on
118 positive levels across the sixteen slot and strip choices.
Expanding every width filter independently visits 43,122 offsets.
There are only seven distinct computations, two first strips, one
early strip, and four rear strips. The active slot orders agree in
all 64 front suffixes and 16 rear masks.

## Equality of levels

Use the same policy function on both sides, indexed by slot and
credit. For any first slot the width list at depth zero is empty.
The lists at depths one through eight implement the clipped
intervals of the front proof. The far list also includes zero,
whose clipped size is zero. For any later slot the offset range
ends at half the depth size rounded down, as in the rear proof.
In each case subtract the loss with truncation. Filtering for a
positive credit commutes with this truncation. The two-depth
calculation in the linked proofs thus gives the exact multiplicity.
The list of credits is the descending list of the corresponding
positive endpoint credits.

The first field is 1024 times that multiplicity. The second uses
one term per nonempty depth. At a first slot it is twice the
depth size for the near endpoint and the depth size otherwise.
At an early slot the available delay is at least twelve, so the
two delays are nine and ten. At a rear slot with local index d,
the available delay is 11−d. In these last two cases the test
against the endpoint credit distinguishes the delays. The two
fresh fields vanish before slot eight. At slot 8+d the age is
4+d+j at depth j. The multiplier vanishes below age nine and
otherwise equals two to the power 11−max(9,1+d+j). This is
exactly the two-wide multiplier. Adding the depth terms proves
equality of the four fields. The order, policy and fields
determine the entire list of levels.

## Equality of rows

At each slot replace the 521-step cook with the fuel-free output
by WarmCook2752.depth. The lists have at most eight entries, all
positive, and every root is at most 512 by the start and invoice
inequalities. A zero root returns the input unchanged. Thus
filling an absent slot with a zero root leaves the row unchanged,
even when later slots are active. Apply this identity by induction
from the last slot to the first.

On the front, set the shift to zero and use count k at the owner
slot d. The remaining possible slot numbers are 5,6,7 restricted
to those exceeding 4+d. The active ones are precisely 4+i for
the selected bits i>d. For each such i the time is 29+i and the
count is q. Both strips have the same remaining slots. For q at
most 28, the pad is at most 194, so its product with the anchor's
second field is at most 388, below 1024. The maximum stays 1024
for the fixed pad twelve as well. Since the two fresh fields are
zero and the increment at degree zero vanishes, the anchor
increments agree at every index. The same factor of two to the
power 32 and the same pointwise addition give the joint row.

On the rear use a mask v below sixteen. The reduction from q to
the supplied count l occurs precisely for masks four and eight.
Indeed, the selected list must have a single member at least two.
The active slots are 8+i for selected bits i. Their time is
33+i and both programs use the same count. The pads and fresh
modes coincide, proving rear equality. For the original ledger
use l at most q as required by the rear invoice comparison.

Consequently a successful front or rear book check gives the
original digit by WarmSource2752.left_eq or right_eq, provided
the degree does not exceed the checked degree and the component
indices do not exceed the degree. These are conditional
certificates. They do not assert any book passes.

## Lean cost

Keep the policy, q, word and rows symbolic. Use the shared
first and early slot formulas to remove the owner index from
field comparisons. Compare a single fixed list at a time by
definitional equality of the fields, without evaluating any
policy or row. The largest fixed list reads seven times 510
offsets. The four rear choices require at most eight times 264
each. Check isolation on sixteen masks and prove the slot
transformation by filtering a four-element list. The rest is
rewriting by the existing fuel, zero-root and book lemmas.
