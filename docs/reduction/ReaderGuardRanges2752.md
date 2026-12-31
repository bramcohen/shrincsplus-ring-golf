# W19.75 Two guard maximum sums by interval addition

At cae8a714ff this replaces the g0 and g8 sums left in W19.73.
It is independent of the g1 cut W19.74. Let p = (a,b,c) be a
first triple and q = (d,e,f) range over the second triples of
positive weight w(q). Both lists use the same 122 distinct triples,
with sum 22 and coordinate limits L = (11,13,22). Define

    V(x,y,z) = 2^(48·(rect x y z + if y=13 then rect x 13 0 else 0)).

Write p∨q for the coordinatewise maximum. The required two sums
before the factors 4 and 4·2^24 and first weight are respectively

    A(p) = ∑ w(q) V(p∨q)
    C(p) = ∑ w(q) V(a,max b e,max c f).

This follows from the g0 and g8 definitions since max b e = 13
iff at least one is 13 on this domain.

## Constant and single-coordinate terms

Let H(p) be the total weight at q ≤ p coordinatewise. For a position
i and value v let p[i←v] denote replacement. Define

    D(p,i,v) = H(p[i←v]) − H(p[i←v−1])     for v ≥ 1.

This is the weight with qᵢ = v and both other coordinates bounded
by p. The two boxes are nested, so natural subtraction is exact.
Compute H from the weights by three inclusive prefix sweeps as
in W19.71, or verify the existing rect against that computation.
The name rect alone is insufficient to establish this identity.

Partition A by the coordinates on which q strictly exceeds p.
There can be at most two, since both sums are 22. With none, q = p
and the contribution is w(p)V(p). With only i, the contribution
is the sum of D(p,i,v)V(p[i←v]) over pᵢ < v ≤ Lᵢ.

For C use the same argument with p' = (11,b,c) in the comparisons
while keeping a in V. With no excess contribute H(p')V(p).
With one excess use D(p',i,v)V(p[i←v]) for i = 1,2, indexing
from zero. Reuse the same V values as for A. The only remaining
case for C is e > b and f > c, which implies d < a, so its value
is exactly the corresponding two-excess contribution to A.

## Two-coordinate terms

Fix the nonexceeding coordinate i, and let j,k be the following
two indices cyclically. Put t = pᵢ and x = pⱼ. Then pₖ = 22−t−x
on valid queries. When qⱼ > pⱼ and qₖ > pₖ we have qᵢ < t by
the sum constraint. Conversely for qᵢ < t those two strict tests
are exactly the half-open interval

    max(0,23−t−qₖ) ≤ x < min(Lⱼ+1,qⱼ,23−t)

on the valid query domain. Throughout the interval the maximum is
q[i←t]. For each i,t initialize a signed event array to zero.
For each nonempty interval add w(q)V(q[i←t]) at its lower endpoint
and subtract the same amount at its upper endpoint. Prefix sum in
x gives the answer for all queries with that t. Indeed a single
interval contributes its value times the difference of the two
indicators that x has reached each endpoint. This difference is
one exactly inside the interval and zero elsewhere. Distributing
over the finite list proves the prefix invariant and nonnegativity.
Keep the terminal event at Lⱼ+1. Off-domain positions do not enter
the theorem. Sum the three resulting entries for A and reuse just
the i = 0 entry for C.

Check the positive list and its coordinate bounds once. Generate
and certify each shared table against its defining recurrence,
then rewrite each histogram row by these identities. This preserves
all eleven batch boundaries and the W19.72 scalar projections.

Run python3 -I -B docs/reduction/scripts/ReaderGuardRanges2752.py.
All 3864 prefix cells and both sums at every live row match. The
pilot uses 122 diagonal values, 2716 shared single-coordinate values
and 2417 interval values, totaling 5255 evaluations of V against
29768 direct occurrences. The scans visit 766 positions besides
the terminal events. The comparison excludes box lookups, event
updates and table checks. Reserve +18000 B incremental on W19.73,
0 μG and no CPU credit. Compare the extra integer arithmetic and
table reductions against the saved shifts, including peak memory
and printed axioms before adoption.
