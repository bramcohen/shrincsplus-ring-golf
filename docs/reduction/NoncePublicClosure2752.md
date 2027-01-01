# Public eligibility and the W3 witness (R.13.7)

Carbon3GoodAtNormalizedR54 at 77500d574c correctly identifies that a
fixed Paid value need not stay eligible. The stronger conclusion about
higher does not follow. In suite G4 the universe explicitly excludes
every place-1 run with owner-0 byte different from 1, including runs
with scan_depends_on_p0_direct = False. At raw 5 take the two tables

    y = (1,2,0,1,2,0,0)
    z = (1,2,0,2,2,0,0).

The model witness (1,5,y,False) fails the direct test at z. The excluded
witness (1,5,z,False) passes it, with the same modeled leaves 59 and
carry 14. The Lean analogue uses firstPaid, whose index is zero and
whose prior list is empty. There is no prior owner-0 scan to preserve.
This explains why replacing the witness matters. It does not claim a
concrete cryptographic instance for the seven model coordinates.

## Exact existential equivalence

Define PublicEligible raw h x by the first four clauses of EligiblePaid
and replace the last clause by agreement with h on SearchPublic only.
Then for every raw,h,p,c,

    (∃ x, x.p = p ∧ PublicEligible raw h x ∧ (result x .ht0).2.2 = c)
    ↔ (∃ x, x.p = p ∧ EligiblePaid raw h x ∧ (result x .ht0).2.2 = c).

The reverse implication restricts to SearchPublic. For the forward
implication use the construction in NonceAwayEligibility2752 with the
same background at both ends, b q := if Direct q then h q else x.h q.
Only two places there used the original direct agreement. A common
query has no row, so if direct it is SearchPublic. A public search query
is already SearchPublic. Therefore b preserves root, top leaves, fullPass
and every public search answer. The coefficient, schedule and first-trial
arguments are unchanged. The lemma publicRing itself consumes no direct
agreement from the left after fullPass and search agreement are supplied.
Use its cut and carry to obtain the right witness.

More generally, move this public witness between backgrounds whose
mixed answers agree on the original schedule and whose SearchPublic
answers agree. The exact same proof applies, changing only the equality
used for public answers. This factors the existing moveAway proof and
gives a second route for clients using a public-only eligibility spec.
The ordinary EligiblePaid definition and its callers remain unchanged.
