# Condition on common builder calls without observing search coordinates

A paid stage starts on an exact observation cylinder `Cyl S v`.
Its physical builder calls are common, but they need not all belong
to `S`. For instance a builder may read a new common bit, then select
the next labelled row request according to that bit. A selector using
only the old observation and zero previous row replies cannot in
general choose the first labelled request for both values of the bit.

Fix a concrete local setup computation `P : OracleComp HashSpec α`
from the fixed stage-start configuration. Use the same convention as
`hashOf` for inputs outside the finite domain. For a completion `g`
write `D_g` for the in-domain coordinates in the actual ordered calls
of `P`. Define the local observation to map those coordinates to
`some (g q)` and all others to `none`.

For any `g₀ ∈ Cyl S v`, put `T = S ∪ D_g₀` and
`w q = g₀ q.val`. The intersection of the old cylinder and the fiber
of the local observation at `g₀` is exactly `Cyl T w`.

- From equal observations, the values agree at every coordinate in
  `D_g₀`, by comparing the `some` entries. The old cylinder supplies
  agreement on `S`.
- In the other direction, agreement on `T` gives agreement on all
  actual calls of `P` under `g₀`. At a call outside the finite domain
  the two hashes agree by construction, so this requires no
  assumption that the local setup calls are all in-domain. The
  existing ordered-call replay lemma gives the same call list and
  evaluated result. The observation is equal because the same list
  selects the same coordinates and their replies agree.

The fibers indexed by realized local observations are disjoint and
exhaust the old cylinder. Therefore a uniform local estimate on every
fiber gives the estimate on the old class by summing it times each
fiber's mass. The setup result and its raw charge are constant on
each fiber, including repeated calls.

Suppose an in-domain query has a positive current-row label, the
old observation excluded it, and all calls of this setup run are
common. Then it is outside both `S` and `D_g₀`. Membership in
`D_g₀` would make the same packet both common and row-labelled,
contradicting the two values of `row2752`. Thus conditioning on
the actual common builder transcript does not observe any
positively labelled current-row search coordinate.

For the physical application, choose the local setup computation to
stop at the builder and seek handoff of the same stage. Its
`LowerPacketSplit` gives the common proof on its builder list,
and the builder-to-seek setup is an empty-query prefix.
The physical setup-to-search composition and the subsequent labelled
ordinal identification are separate inputs.
