# Physical inputs to the position law (6.2.2.13)

Let C be the entering center subtype, D the tagged required
subtype and E the tagged extra subtype. Given an order
p : Fin m ≃ E, compose the sum equivalence induced by p with
blockParts to obtain e : C ⊕ (D ⊕ Fin m) ≃ BlockNames.
Use the finite universes of D then C as lists, mapped into the
second-left and first summands, respectively. Use
i ↦ e (inr (inr i)) for the extra positions. The lists are
individually duplicate-free by injectivity, disjoint by cases
on the sum, and exhaustive by applying the inverse of e.
Their lengths are card D, card C and m. The order of C and D
does not enter the position identity.

For a date assignment d set the birth on a name by decoding
with the inverse of e. The three values are 0 for C, M.force
for D, and (d i).val+1 for the last summand. Cancel e against
its inverse to obtain all three hypotheses of visiblePositions.
For the actual d use (p i).1, with support proof. Then this
birth function equals bornAt provided M.force is the required
date plus one on every member of D. Prove by cases on the
preimage. The two arrival cases use that blockParts preserves
the tag, including when the forced and extra labels share a
date. The remaining input card D = forced M includes the empty
case, where the date condition alone would be vacuous.
