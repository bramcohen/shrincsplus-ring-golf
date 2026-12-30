# The gap after a release

At the date s of any request the requested point has displacement in
[512,1537] modulo 2049. For a guard this is the hypothesis distant.
For a normal request write s=a+h with h≤9. The point before reduction
is 2^h w(a)+1024+x, with 0≤x≤2^h. Subtract the target continuation
2^h w(a)+v, with 0≤v<2^h, to get the claim. Thus the helper at the
request cannot be central or within one step of the center.

Write L=endAt(C,b) for the release, where b=0 initially and b=d+1
after an enabled request at d. Suppose b≤s, using strict date ordering
on repeated names for the latter case. If s<L the helper is central at
s, impossible. At L it is within one of center. Indeed if b<L, use
centrality at L-1 and the two binary steps. If b=L and C(b), use zero
displacement. If b=L and not C(b), the initial case and an ordinary
arrival are impossible. This is the immediate near case, whose site
is the translated source and whose bit equals the target bit, giving
displacement one. Thus L≠s and L<s.

If C(L), then L=44 and s≤45 forces lag at most one. The release_low
bound rules out positive delta. If not C(L) and b<L, the central
maximum includes this departure at L-1. If not C(L) and b=L, use the
immediate near allowance. In all three cases the release site on the
auxiliary tape is the physical one since L≤44. The destination on the
auxiliary tape is the requested point by the separate last-tip proof.
Consequently the same inequalities hold for Visits.leg. In particular
no off-center assumption at truncation and no actual direction bit at
44 are needed for this gap proof.
