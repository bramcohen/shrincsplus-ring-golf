# The transported member table (R.9.3.B, R.9.3.C, R.13.4.3)

The installed statements in NonceOfferedEligibility2752,
NonceOfferObservation2752, NonceOfferIssuedEvidence2752,
NonceOfferMaskCuts2752, NoncePrefixMask2752 and
NonceWinnerInstallation2752 use a single section parameter

    [MemberTab (Member F T a D R) D]

after the binders for F,T,a,D,R. In particular the standard member
table in those arguments means the one supplied for the draw. There
is no canonical global instance. At ConcretePopulationSpec the caller
sets this parameter by letting the local instance be S.memberTab.

Fix an arbitrary such instance before forming the ordinary hash.
The member background is MemberTab.tab t in both ordinaryHash and
the installed row. Use exactly this instance in sourceRows,
directRows, compiled, installedDraw, runTrial, issuedSource and
the offerCarry construction. In particular the hash of issuedSource
is definitionally the one in IssuedEvidence. The winnerData change
does not alter the table argument, hence the proof of winnerSource
still uses reflexivity.

This is a parameter of the construction and requires no equality
between the transported table and the original coordinate projection.
The observation before installation has no member-table parameter.
Theorems on an abstract source such as prefixMask_iff likewise need
no member table.
