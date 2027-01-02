# Realize every suffix tape on the installed tagged grid

Fix the installed template P for members with auxiliary factor
`Tp (min 4 (Q - 2)) × R'`, and the row maps `tagRow` and
`obsHead` used by ReaderSourceObservation. A live grid point is
a carrier with a readiness witness and two fixed halves. A tagged
point also records b and its equation `gridTag = some b`.

Write the carrier in `P.flatten (Q - 6)` coordinates as
`((r,t,d),e)`. Here r is the row containing the entire prefix
tape, t the auxiliary table, d the suffix, and e the spare index.
For any new suffix d', construct the carrier using the inverse
equivalence on `((r,t,d'),e)). Keep the two halves. By the
equivalence laws the row, auxiliary table and spare index are the
same. Readiness depends only on the first row coordinate, so it
holds at the replacement. The definitions of `gridRow` and
`gridPrefix` use only r and `stripPrefix`. Both stay fixed, and
`gridSuffix` returns d'. Because the tag is computed from
`gridRow`, the same b witnesses the replacement's tag.

The paid-copy member is the first projection of
`(P.link (Q - 6)).symm` on the live carrier. By the expression for
that inverse, its value is r; the replacement changes only d.
Proof irrelevance identifies the membership proofs. Set the
copy's head to `obsHead (gridRow ...)`, and use the same
`gameAt ... b` for both copies. The installed paid-copy
constructor therefore has exactly the same compiled tree,
ordinary schema, tag, digest and lookup after the replacement.
It changes only its suffix. This establishes `AllTapes` for the
actual live tagged carrier rather than for an extension of an
arbitrary set of copies.

On ConcretePopulationSpec, take its `P`, `tagRow`, `obsHead`,
and the game at the given initial slot. A non-idle grid point
belongs to this family because `idle_of_unusable` assigns none to
an unusable point, and the installed draw's usable test is exactly
the carrier readiness test. Both halves and the initial slot stay
fixed. This permits applying the exact optional-word condition on
the same source used by the observation law. It does not establish
the cross-member equality of the optional replies.
