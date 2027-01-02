# H3 terminal generation weights

This is a specialization of FinalDate (2) and (3). The existing
LateCount count polynomial stops at 30 and Wide fixes height 11.
Here we need heights 2 through 9 and degrees up to 45, with a
weight on the last edge.

Fix height h, endpoint S = 2^h and natural terminal fee F(i).
Write C(m,l,r) for the full-height total at length m+1. Sum over
legal i<h at (l,r), using t the exclusive right endpoint of its tile.
For m=0 contribute F(i) if t=S and zero otherwise. For m+1 contribute
C(m,r,t). This upper bounds the sum of F(generation) on the Finset
of routes at every cap ≤ h. Indeed the route set is covered by the
union of the legal cons images at that cap. A one-tile route ends at
S. With a positive tail the final tile is unchanged when consing,
so induction and nonnegativity suffice, including across duplicates.
Taking F=1 bounds cardinality. Other fees need only F(i)=2^i and
F(i)=D−[i=0] for D=2^(40−(j+1)) at j<39. At j=39 off is zero.
Multiply the constant and exponential fees at stop 44 by sizeFactor
of the requested degree and divide the latter by 2^(44−(j+1)).
At stop 40 divide the two nonzero fees by D. This gives exactly
the full-generation enumeration used by the replay.

For F(i)≤512 at i<h and h≤9, C(m,l,r)≤512·9^(m+1), strictly
below B=2^160 for m<45. Hence pack 45 coefficients from degree
one, with digit zero for degree one. The packed row is the sum of
F(i)[t=S] + B·(child mod B^44) over legal i. No zero-degree
coefficient is stored. At r=S the whole row is zero. Because t>r
and t≤S one can reuse Wide's descending interval subdivision with
this new recurrence. Coefficient extraction by division and reduction
modulo B recovers the exact weighted sum through degree 45. No
bound on the number of paths of degree above 45 is required.
