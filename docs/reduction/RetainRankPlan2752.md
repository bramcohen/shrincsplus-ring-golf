# Sparse terminal menu plans from one root

## Approach

Construct a candidate plan for WarmCoverage2752.sufficient directly
from the list of levels, the degree and the requested root. This
avoids generating a static table of plans for every shifted root.
Use the plan only through the existing coverage check and fallback
in RetainDemand2752. The price proof requires no trust in the
generator. In particular the table of counters below is not used
to establish coverage.

## Estimate

For each load, use the two unshifted first roots at count zero
at each of four slots, and the seven invoices at full count.
scripts/RetainRankPlan2752.py compares every packed row with the
recursive schedule of warm_normal_2752. The first count is the
sum of the number of levels times the root over the fifteen queries,
the second counts removal of pending requests, and the last counts
live nonterminal actions emitted. A fallback filling all levels
scans the first count of positions before removing impossible
and terminal actions.

| Load | Full scan | Requests | Actions |
| ---: | ---: | ---: | ---: |
| 6 | 45032 | 502 | 245 |
| 12 | 40900 | 1668 | 972 |
| 20 | 35394 | 2514 | 1694 |
| 28 | 29888 | 2324 | 1999 |

## Algorithm and proof

Use two natural numbers to represent the pending requests in the
current and next level. Store degree d as d+1 in six bits at offset
6(r−1), with zero for absence. The maximum requested degree is at
most 31 and the largest residual is 512. Raising a digit adds the
positive part of the difference shifted to that offset. The result
is at most 32 in that field, so there is no carry. Residual zero is
terminal and is never stored.

Pop the highest nonzero digit by dividing the binary logarithm by
six to find its index. Each same-level child has smaller residual
since each level value is positive. Thus a residual is removed
at most once in each level, and 512 removals suffice. The largest
degree attached to that residual covers all the smaller incoming
requests by projection. A terminal or impossible request needs no
action. For a single action send the residual minus each available
value back to this level at degree d−1. For a repeated action send
residual r−jv and degree d−j to the next level for j from zero to
the smaller of d and the ceiling of r/v. These are exactly the
child requests tested by WarmAction2752.test. Process all requests
in the current level before starting the next.

Prepend each emitted field r−1+512d by shifting the old code left
fourteen bits. The field is below 16384. Reading from the low end
now visits increasing residuals. Every same-level child has already
been processed at that time and the next level is evaluated first
by the scan. This is the reverse order of the construction. Even
if an input violates the scheduling assumptions, the checked
selection is safe. On success the returned plan has passed
sufficient by the guard. On failure the original fallback proof
applies. Budget the Lean checks for the plan separately from the
fees, with one small root probe and no normalization of a menu word.

## Coverage probes

At q = 6, slot 8 and residual 495, the plan has thirteen live
actions. The local proof of its action count and sufficient took
4.41 seconds and 530,169,856 resident bytes. At q = 28 use slot
8 and residual 435 with 234 removals and 214 live actions. These
probes compute only the Boolean coverage and number of actions.
They do not compute the table of menu prices.

The high-load probe passed locally in 8.35 seconds with peak
resident memory 1,257,521,152 bytes. The same check can be run
with (6,495,13) in place of (28,435,214).

```lean
import RetainRankPlan2752
import WarmPolicy2752
import WarmSlot2752

open RetainRankPlan2752 WarmCoverage2752
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def fs28 := WarmSlot2752.menu 8 false (WarmPolicy2752.policy 28 8)
def p28 := hint 28 435 fs28

theorem test28 : sufficient 28 fs28 p28 435 = true ∧ (p28.map Prod.fst).sum = 214 := by
  decide +kernel
#print axioms test28
```
