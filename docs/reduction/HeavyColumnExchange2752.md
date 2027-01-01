# Separating tested columns without changing the rank strip

Fix one term of RetainedContact §8 before averaging. Include the
target in the index set I of tickets. The tested names are an
injection e from J = Unit ⊕ (Fin c ⊕ Fin n) into I. The target is
the first summand. Centers and named witnesses are the other two.
The injection must be fixed for this term. No statement is made
about conditioning on adaptively chosen names.

Use Reentry.drawAll to separate cores (owners and 44 directions),
the complete rank strip, residual owner bits and columns C. Adjoin
an independent uniform vector D of J columns. Swap C(e j) with D(j)
for each j, simultaneously. This is an involution by injectivity.
In particular, for arbitrary rational G on I columns unchanged by
overwriting the tested ones and arbitrary H on J columns,

    avg_C G(C) H(C ∘ e) = avg_C G(C) · avg_D H(D).

Indeed average the original expression also over D, swap, then
factor the independent averages. The untested columns stay fixed.
This is the full-column variant of the one-bit comparison in
Uniform2752LargeSweepColumns at af03faba05. It retains even the
untested residue, which can be ignored in a position charge.

Apply this at each fixed core, rank strip and residual owner vector.
For G depending on the first column bit only outside the tested
set, its average equals that with a vector of independent fair
bits, one per name, the tested bits ignored. This follows from the
bijection splitting a function into a product into two functions.
In the original tickets that bit is turn 44, and the core contains
all turns strictly earlier than 44. The terminal column is drawn
at the core site at 44 by sameEnd. A pointwise upper bound must
hold for the full tickets and respect these allowed observations.

Use H the guard indicator at site x, center displacements zero
and additional displacements d. Split the functions on J into a
target and the two ordered vectors. The sum is fixed x c d.
The cardinality of the sample space is 1020^(1+c+n), even with
equal coordinates of d. Thus only the position and rank charge
remains after this exact factor. It can be bounded after summing
over ordered lists by K(r/2048)^n, giving precisely fixedRate.
