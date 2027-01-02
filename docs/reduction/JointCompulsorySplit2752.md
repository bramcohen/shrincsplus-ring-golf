# One compulsory position across four dates (6.2.2.13)

Take Y = putCols k f (a,r) tag and the recipe d at Y from
fromTickets. Assume its family event at Y. For every s : Fin 44,

    d.removeAt s ⊆ arrive k a r s.val.

Indeed, shared holds by placed using the first conjunct of the
event. The plain and free placements have no forced pair. The
last branch records (t,l) only when ArrivesAt holds for label l
on date t of Y. Membership of removeAt s identifies both
components. Apply arrivePins at s to return to the original draw.
There is no assertion about the recipe chosen at (a,r).

For block b : Fin 11 use s i = 4*b+i on Fin 4. Let B i be the
original arrival set at s i and D i the removed set. As in
JointStableDates, Tagged retains the date component. Then

    Tagged D ⊕ Tagged (fun i => B i ∖ D i) ≃ Tagged B.

The forward map keeps both fields and uses inclusion. It is
injective by the disjoint membership tests and proof irrelevance,
and surjective by deciding removed membership at the indicated
date. Tagged D is subsingleton since two members give the same
some (s i,l), and s is injective. Hence the number of ordered
extras plus either zero or one compulsory position is exactly
the number of arrivals. Adding the entering centers on both sides
gives the physical block index equivalence. This counts a label
that leaves later in this block once, even if it is absent at the
end of the block.
