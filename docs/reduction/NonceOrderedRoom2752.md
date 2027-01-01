# Ordered and winner Room on the matched accessor (R.14.1)

Use T, a, D, Q, dk, flat, base, fresh and same from NonceMovedRoom2752.
Let R = Tp (min 4 (Q - 2)) × Fin dk.N and take the MemberTab instance
liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same. Fix a base owner
X and base menu b. Suppose for every member u, at e = liftedMove2752 u,

    decoded e = ((d.row u).seed, (d.row u).signing.salt)
    X.one = f.one u, X.two = f.two u

and b agrees with (d.row u).input on recorded, examined, keep and fixed.
Theorem orderedRoom gives SignedRow.Room on directRows of orderedData d
(offerInputs input f). Thus winnerRoom_iff gives the same Room on
winnerOrdered input d f hb Q. The point and the remaining fields of b
are arbitrary. No assumption about nonempty members is needed.

Use liftedRoom with M at tickets t, label v and table h defined by
AllRow.mask on the raw ticket value, X with seed replaced by v.1,
b and key i j. AllRow.stable and safe apply before restricting to
members. At e, unshuffling gives e.2.1.1 as raw, which equals u.val.2.1.1
by liftedPerm2752_raw. The accessor gives e.2.2.1 by definition. Use
the decoded equality and mask_congr followed by memberMask. For fixed
values rewrite raw and the decoded pair, then apply memberFixed at the
ordered data, which preserve the underlying row. No occurrence of
mask stability, fixed equality, live transport or joint physical
sampling remains in the hypotheses.

For the intended constant recipe, one may set one and two to zero and
the four predicates to false. A stronger constructor takes any d and f
and overwrites precisely the listed fields, using the decoded pair at
each member for seed and full salt. The equalities then hold by reduction.
This construction says nothing about fees or hit counts for a different d.
