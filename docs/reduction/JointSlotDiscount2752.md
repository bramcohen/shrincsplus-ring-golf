# Integer slot discount (staging)

Let S be a matrix slot with fee F, maximum M. Let u and C
be positive site and fee denominators. Let n be a natural
lower bound on the actual excluded count on each nonzero
monomial at an ordinary root t, potentially witnessed by a
different site in each monomial. Assume H t ≤ F/C, each site
has P y ≤ M/u, and each nonzero monomial contains a y with
Q y ≤ max (P y − n) 0. Then Model.Discount holds at t when

    S.excluding u n / C ≤ H' t.

Use cap=M/u, d=n in its second alternative. At M=0 both
required charges are zero. For M>0,

    max (M/u − n) 0 / (M/u) = (M ∸ u*n)/M.

For u*n≤M cast natural subtraction and clear denominators.
For u*n>M both sides vanish. Multiply the bound on H by this
nonnegative factor, commute division by C, then apply round_up
at denominator M. If Q y = max (P y − d y) 0, it suffices that
n ≤ d y on a witness. Empty nonzero monomials do not meet
this condition. A dummy first root uses the unchanged-charge
alternative instead. The matrix chooses n=c for ordinary slots
strictly before the relative first position, and n=h after it.
The equality case has unit charge and must bypass this lemma.
