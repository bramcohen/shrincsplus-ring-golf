# Linked tape cost on the pre-exchange direct carrier

W21.131 applies ShellNonce2752 section 5.9 on directRelease 3d72564d9.
Use its Q, d, b, rows and L. Let N = Q−6, D = domain a Q and P be
the plan of the compiled direct rows. The pre-exchange exterior is
Rows T a D R × Tables D × P.spare. At ((r,t,s),z) apply the inverse
of P.flatten N to ((r,t,z),s). In reverse, flatten the carrier and
move the tape back to the final coordinate. Both compositions are
identities by the product projections in Template.flatten.

Usability of the reassembled point reduces to eligible F T a D R r.
For a usable exterior, the suffix projection of Template.expanded
takes the final coordinate of the inverse link. This is z by the
same projections. In particular the table and spare stay fixed
while z varies. Neither the final permutation nor an inverse choice
of the destination is involved.

Apply hL_pop_of_preExchange with this equivalence, usable exteriors
as above and H = 2^128. The remaining inputs are N ≤ 2^127, L false
on unusable points, the nonterminal and ordered time-pair events
with their covering implication at the reassembled point, and the
two bounds on the sums over all tapes for fixed usable exterior,
halves and times. The ordered case retains v < u. The result charges
the full carrier by the factor 6 N floorQ². This application supplies
no physical event construction or conditional probability estimate.
