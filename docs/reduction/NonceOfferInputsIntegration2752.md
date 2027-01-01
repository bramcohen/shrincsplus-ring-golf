# Using one owner input for R.9.3.A and R.9.3.C

Inside SignedRow let I be the sign input and f an arbitrary OwnerInputs
on the installed member type. Put F := offerInputs I f. The four fields
of F are the start at offerCarry, the existence of an eligible paid run
at this member and place, f.one and f.two. In particular

    F.withCarry I offerCarry = F

by reflexivity. Both sides are constructor applications with identical
fields after unfolding. This does not use proof irrelevance for any
two different higher predicates.

## Reached and inactive branches

For all d, hb, Q, t of the types in Uniform2752NonceMemberCarry,

    reachedStart_offer I d F hb Q t
      : ReachedStart d F hb Q t

    paidCells_offer I d F hb Q t
      : (issuedSource (orderedData d F) hb Q t).ReachedPaidCells D

hold by definitional conversion. In particular the final conjunct in
the signing branch of PaidOrderedInputs at F can use the first term
for every t, independently of the row witness. The same F supplies

    paidInactiveSuccess I d f hb Q sites back inside
      : PaidInactiveSuccess d F hb Q sites back inside.

The use of F in the first two proof terms and f in the third is
intentional. The third term installs both fields itself.

## Remaining arguments of the draw theorem

With the instances and parameters from Uniform2752NonceOwnerRanks,
the application is

    paidOrderedDraw d F hb Q sites back inside u rep messages agreement
      (paidInactiveSuccess I d f hb Q sites back inside) h

and concludes AtDraw (paidOrderedRows d F hb Q) Q sites back inside.
Here u must be the readout for this very draw. The representation,
message membership, DirectAgreement and the remaining parts of
PaidOrderedInputs are still needed. In particular this substitution
does not prove the prior grants, dispatch cuts or mask exclusions.
No change to the row cache or the draw after proving agreement is
justified by this substitution.
