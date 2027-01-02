# Identifying the fitted physical HT3 input list

Let (x=mathrm{mixed} raw H) for the fitted source. The
physical list `inputLeaves` is `Top.triples` applied to
the physical leaf evaluation. The existing `leavesEval`
theorem rewrites coefficients to the zero-secret reference
program. Its evaluation agrees with the (x)-evaluation:
on an unclassified query both mixed tables use the same
raw reference, and on a classified query of the top leaf
walk, `firstTree` and `Scheduled` give the same answer.
Use `evalList` on precisely that top leaf walk. This gives
the same list-level equation as `trueLeaf) directly from
the coefficient and schedule witnesses.

The terminal-query induction can be done for `chainL`
itself, independent of a lower physical layer. For a
nonempty listed call at step (k) with (m) turns, its
last node is the projection of a query at step (k+m-1).
If (m=1) the head query is that query. Otherwise
`Listed.parts` supplies the listed continuation at the
actual next node. Its returned list is nonempty by the
definition of `chainL`, so prepending the previous node
does not change the last node. The class of the terminal
query is `cls_step` at the exact terminal step.

Induct through `chainsLs` to get the same conclusion for
the digit at a selected index in its result list. The first
digit is the head result, and a later digit is an index
in the evaluated tail with the actual current end
appended, as in the lower-builder argument. At layer 3
the three final digits 19, 20, 21 all have width 43,
so the terminal step is 41. Thus the three nodes used by
`Top.triple` are projections of queries with the three
canonical endpoint classes for the given leaf.

For a listed `walkL 0 3 0 count first co` whose range
lies below 412, prove that mapping `Top.triple` over its
result gives the corresponding run of projected triples.
At the successor case `Listed.parts` supplies the
listed leaf with the actually refreshed coefficients and
the listed continuation. Apply the digit result to the
head and the induction hypothesis to the tail. This
does not require a formula for the refreshed coefficients.
At `first=0` and `count=412`, `scanInput) is the
resulting list of triples.

The placed or inverse scheduled-terminal theorem gives
each of the three physical replies at its canonical
endpoint. Apply the measurement/inverse endpoint
compatibility and `tau_shift_eq_reference`, and convert
the projected natural to its 129-bit node. This proves
the precise tagged input equality for the fitted top
selector. It still depends on endpoint compatibility
when the fitted source is not the measured placed table.
