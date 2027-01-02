# Bound installed frame demand by the ideal stopped clock

At an internal node let `T` be the budget for produced outputs and let
`τ(T)` be the number of alternating draws in the ideal residue tape needed
for `T` matches, capped at the tape length. Give the left and right
children budgets `(τ(T)+1)/2` and `τ(T)/2`, respectively. At the top root
use the allowed number of offers as `T`; this frame issues callbacks and
does not itself produce a record.

Use the installed search invariant `Upper.Front` at a zero cursor.
If `n` outputs of the frame have been used before half-step `t`, its
empty remainder gives `disc(t).length = n`. Provided `n < T` and a new
draw is within the tape, the characterization of `tauH` gives `t < τ(T)`.
For even `t` the prescribed left draw is at rank `t/2`, strictly below the
left budget. For odd `t` the prescribed right draw is at rank `t/2`,
strictly below the right budget. The in-range premise follows for a
realized catalog seek from `Front.next` and `Sizes.demand`. If only a
prefix is coupled, equality of the residue prefixes at that half-step is
sufficient to compare the discovered counts, since `disc(t)` uses just the
ranks already drawn. The statement requires that prefix agreement and the
alignment of the installed frame and ideal node.

For the physical bookkeeping, mark any outstanding request for one more
record at a nonroot frame. A descent takes place only at a zero cursor
and starts one request at the chosen child, whose current count is below
its budget by the preceding step. The count at that child stays fixed
until the insertion that services this request. That insertion increases
its count by one, making it at most its budget, then returns to the parent.
While the child is active, every descent it initiates has its same pending
output and hence its own produced count remains below budget. No descent
at a saved cursor is needed to continue a matching row. At the root,
before the final offer, the number already offered is strictly smaller
than the number of offers in the realized prefix ending there. The
argument thus bounds the records in a final offer heap without requiring
an invariant about untouched cursors at that endpoint.

The recursively assigned child budgets add to `τ(T)`. At each internal
node, `WShape` includes their sum and both remaining subtree charges.
At a tip, the parent has paid one per record and the tip adds
`(weight-1)` per record. Induction over the shape therefore identifies
`WShape` with the total nonroot weighted record budgets. The native
weighted record bill at a terminal offer is bounded by that ideal
budget whenever the physical residue prefix agreement and demand bounds
hold. This does not assert those agreements for the installed run.
