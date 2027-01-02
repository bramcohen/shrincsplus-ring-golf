# Reducing a profile before addition (6.2.2.13)

Let trim a xs retain atoms with degree at most a and weight xs
be the sum of all third coordinates. Then

    theorem trimMass (xs : List Atom) (a B d i : Nat)
        (hb : weight xs < B) :
        mass (emit B xs) d i % B^(a+1) =
          mass (emit B (trim a xs)) d i

At any d,i the selector is 0 or 1. Every retained contribution
is therefore bounded by its weight times B^a, since B is positive.
The retained sum is at most weight xs times B^a, strictly below
B^(a+1). For congruence induct on xs. A retained head adds the
same quantity to both sides. A discarded head is a multiple of
B^(a+1), since the degree is at least a+1. Thus the residues agree,
and the retained sum is its own residue. In particular trim cannot
increase weight.

To use this per profile, partition the full observations for a
fixed required mask by target group. Each group's full mass equals
its unrestricted polynomial product. Each group's weight is at
most the full weight, so trimMass can be applied independently.
Adding these equalities over a partition recovers the same trimmed
total for that mask. The partition may depend on the mask. There
is no requirement that the profile grouping agree for different
required masks, only that the original observations agree.
