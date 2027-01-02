# Splitting missed points between the two population budgets

## Approach and estimate

Use the extra allowance in #673 after fixing the visible desk.
The estimate is one Lean module. This concerns R.12.5.u3 and
does not choose a value for the remaining payment allowance.

## Worked argument

Take the actual full grid missed by the optimal admissible
row 7 family. Set B to 6 times (Q minus 6) times the number of
carriers as in #670. Let δ be a nonnegative rational allowance.
The weighted exception criterion with budget B + δ is equivalent
to splitting the missed set between a first part of cardinality
at most B and a remainder of cardinality at most δ.

For sufficiency in the direction from the bound to the split,
choose the entire missed set when it fits B. Otherwise take a
subset of size B. The remainder then has size U minus B, and
casting this difference to the rationals is exact since B is
at most U. Conversely, add the two cardinalities, using the
subset property to recover U without double counting.

The choice is on points of the full product, after assignment.
No tape or half coordinate leaks into a bid. Each missed point
has a usable carrier and a trial satisfying Clear, Agree and
the negation of the original launch event. Hence neither part
intersects the original launch event, and the two parts together
with the covered points exhaust the candidate predicate. The
bounds on δ and on the weighted allocation remain gaps.
