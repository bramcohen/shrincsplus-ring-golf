# Recovering the physical before table

Pass for ReadoutBefore2752 at b629c488f. In the notation of
Uniform2752NoncePoolReadout, SignLogInstalledGridFree.Draw.free
returns an unrestricted permutation ρ with the before equation
on the image and the lastTable equation on the argument. Thus
for e = ρ.symm.trans (u.pool i j), take the conjunction at
ρ.symm w and simplify ρ.apply_symm_apply on the left. Compose
the projections with u.last (ρ.symm w) i j and u.coins (ρ.symm w)
i j respectively. The two right sides reduce to source and
privateTape at e w by their definitions. These are exactly the
two hypotheses of physicalOfPool in SignLogInstalledGridIndex.
This argument also covers fallback points without asserting
that e preserves the ready predicate.

At fixed b the replica type has tickets by tickets_pos and
leaves_one, a choice of R, constant zero table and tape, and
a spare by Template.hasSpare. Use that same spare witness for
the auxiliary product in carrier_nonempty. In the expectation
equality, eliminate the Nonempty physical witness in Prop and
apply Draw.physical for the given test. The other premise of
Draw.transfer is existential and follows separately from
Draw.free. The proof uses no equality between the permutations
obtained by the two calls. Restricting either call to a given
observation would need an additional preservation lemma.
The domain, completeness and footprint inputs remain external.
