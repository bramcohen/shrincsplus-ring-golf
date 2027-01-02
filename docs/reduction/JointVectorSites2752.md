# Changing only rank vectors (6.2.2.13)

Write x[v] = splitVector.symm ((splitVector x).1,v). Applying
splitVector again shows that the core is unchanged and the
eleven observed rank digits are exactly v. Thus drawSite through
44 and sameDir strictly before 44 identify sites and turns of
x[v] with those of x. Apply this independently to all helpers
and to the target. This replacement equals splitAll.symm on
the original outside coordinates and the new inside coordinates.

For a block starting at T = 4*b, all center sets from T to T+4
are unchanged by the site identity. Each arrival set is the
next center set minus the preceding one, hence unchanged too.
Transport BlockNames along these equalities separately on the
entering summand and each tagged arrival. This is an equivalence
which preserves both the helper label and the birth offset.
Padded at the transported name is equivalent to Padded at the
original by center membership and the two turn identities.

In particular the observed atom on the transported name with
word w is rankAtom b (vTarget b) (vHelper label b) birth w.
Nothing here freezes the physical mask, slot decisions, or
recipe under rank replacement. Only geometry and agreement of
the padded bits are fixed. Use the atom equality inside the
mask observation before averaging over vector digits.
