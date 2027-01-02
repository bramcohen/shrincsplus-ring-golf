# Weighted missed clauses on the full installed grid

This supplies the population indexing in R.12.5.u1 and the
quantity used in the second test of ReaderOuterCount2752.
Let S be the shared seeded population, with the same installed
rows, fallback, template, and readout used for issued evidence.
Use the entire PairGrid (S.P.space (Q−6)), including the
table auxiliary, S.P.spare, and both halves. Restrict to the
subtype of grid points z with S.B.usable z.1.

## Identify the copy without dropping any grid points

For each such z set

    idx z = (indexAt S.rows Q sites S.back ⟨z.1,live⟩,
             gridSuffix S.P z.1).

The original paid copy at that index has the actual
gridTag and gridObs. For the tag use seededShared_gridTag
and seeded_copy_selected_tag. For the head, the inverse
template link identifies movedRow of that member with the
permuted gridRow by movedRow_grid. Apply obsHead to that
equation and use the definition of S.obsHead (it is
seededGridHead). For the prefix, gridPrefix is the prefix
coordinate of the member exposed by this same template
link. The suffix is chosen above. The two observed tapes
are the same joinTape of these coordinates, and the starts
and digest are the projections of the already compared head.
Thus the atom is paidAtom of the original family with
seededPaidPrefix. The game and physical leaf are the ones
at this exact tag.

## The missed weight

For rows r and supplied visible targets L, define covered
at a copy index to be terminal signal or an available
ordinary edge whose word belongs to L at its key. Use
ordinary_edge_iff for the same matched copy and
ReaderLeaf.mark_iff for admissible L. This is exactly the
marked predicate at that copy. Define eta at a live grid
point to be covered (idx z), and false off usability.

On the live full grid form the finite set s of z for which
the actual Trial is Clear and has Agree through Q−6,
and for which Trial.I is false. Do not impose eta in
defining s. For each copy index i assign it the fibre weight

    weight i = |{z ∈ s : idx z = i}|.

Then the number of uncovered live, clear, agreed, nonlaunch
grid points is exactly

    U = Σ i, if covered i then 0 else weight i.

To prove it, write cardinality as the sum of indicators on s.
Regroup with Finset.sum_fiberwise along idx. The predicate
is constant within each fibre, so the fibre contributes
either 0 or its full cardinality. Map the live subtype into
the full grid by Subtype.val to obtain the same cardinality
with usability as an ordinary filter. A nonsignalling copy
with no available edge contributes its full weight. In
particular an empty clause is never silently discarded.
Neither the equality nor the weight definition assumes
equal weights per copy or a one-to-one copy projection.

This is an exact reduction of the missed count. The
bound on U with a common admissible L, and the combination
with forced-launch and fee capacities, are separate
inequalities.
