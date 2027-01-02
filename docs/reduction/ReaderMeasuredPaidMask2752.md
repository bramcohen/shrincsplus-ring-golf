# RL-12. Compare measured and paid masks on clear owner rows

Let C be the paid calls for the fixed signing input. Let N be the
measured normalization of C with the fixed entry and the same
zero-exit predicate. N changes only the owner test. The paid calls
test the focused row; N tests the full row. To use the common
discarded-count argument, it suffices to identify their failure
functions. Equality of the two Calls records is stronger.

Fix a table x. The top, suffix and branch decisions ignore the
owner field. The upper carry and the clear predicate at every owner
also ignore it, since the carry is obtained from rec0. Hence those
parts are identical for C and N. For the leaf decision, use
mem_leafField. An owner p that fails the clear predicate contributes
to neither leaf set. On a clear owner p, write c for the common carry,
v for x restricted to the owner row, s for the fixed entry at p,c,
h for extend p (focus E p v), and g for extend p v.

Assume for each i that is live in h that g vanishes on the queries in
reads h s i for which E p is false. Then h = g on reads h s i. On E,
extend commutes with focus and keeps the value. Off E, h is zero and
the hypothesis gives zero for g. If the read is outside the row
both extensions are already zero. This is Owner.Retained for the
focused execution and the full execution. Apply first_retained with
zeroExit to match their first-exit predicates, including the case
that the focused execution never reaches a successful return. Taking
the same negation in Uo₀.W gives equality of leaf membership.
Combining the four sets yields equality of decisions for x. By
at_key the equality holds on the complete key for every raw table
and secret key.

The hypothesis concerns removed values only on live focused reads at
clear owners. It requires neither a support statement about all owner
rows nor a separate comparison of unfocused reads. A sufficient
condition is that every read in the focused trace which belongs to
the owner row satisfies E. The fixed-port and draw membership lemmas
of ReaderFocusedPrepared2752 give examples of that test. They do
not by themselves cover all live prefixes, including paths where
tree preparation fails.

For a measured Factory whose retry, entry and upper calls implement
N, apply the resulting failure equality to the common discarded-count
proof in ReaderMeasuredIssued2752. Its use of policy equality was
only to rewrite failure. A formulation using failure equality also
admits other proofs that the two failure functions coincide. The
argument does not supply the actual Factory or its read hypothesis,
and leaves the installed fee and fibre obligations as stated in the
previous note.
