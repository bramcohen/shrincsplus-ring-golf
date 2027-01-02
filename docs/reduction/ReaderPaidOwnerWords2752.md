# The common focused-owner word interface

This is the word comparison and positive-exit part of PR #679,
and supplies the vector comparison used in PR #683. Fix a place
p, its ordinary zero labels Z, ordinary hash H and focused hash G.
Only these three families of comparisons are required.

1. At Ordered.publicAt p q, G q = H q.
2. At a ring at the packed position of p with row zero or degree
   less than seven, G agrees with H.
3. At ringQuery (packets p (Ordered.canonical p) j), G gives
   H (ringQuery (packets p Z j)).

For G = paidOwnerHash p Y, any query on row p satisfying E is
read from the extension of Y. If in D, its explicit leaf-block
index is the D index paired with its row equation. Use on_row
and the positive focus branch. If outside D, no leaf-block
index can select it and both extensions return zero.

These three families give both conclusions below.

* vectorAt p (Ordered.canonical p) G = vectorAt p Z H, because
  the second family gives LeafStable and hence leafLabels, and
  the third family gives the pointwise tuple function equality.
* At any allowed judgment of the observed owner's current
  labels and snapshot, Ordered.focused p Z H q = G q. Public
  reads use focusedSame. For the dependency branch split on
  t.val < 2 and the option k. The half join has row zero,
  and the two ordinary stepPort forms have degree 6 minus
  their step, hence below seven. They all have the packed
  position and use focusedSame with lowAt. The remaining
  branch is a canonical quarter, using focusedQuarter.

For the positive exit, use an observed success at the exact
focusedEntry for the carry in Uo₀. Unfold observed and use
checkedSome to obtain its At and allowed-read witnesses. Rewrite
the observed result in the read witnesses to the chosen snapshot.
The second conclusion above gives the agreement hypothesis of
at_iff for every read up to and including the first exit, so the
same index gives first Ordered.zeroExit at G. That zeroExit is
definitionally the predicate in ownerExitAt for paidBase.

This interface does not identify two choice functions for the
owner entry. The observed success must already refer to the
joint start from PR #679, with its carry supplied by PR #682.
