# Paid winner rows at the draw (R.13.4.4, R.9.3.C)

Fix the parameters of SignedRow.winnerEvidence, F₀ := offerInputs input f,
d₀ := winnerData input d f hb Q and data := paidOrderedData d₀ F₀ hb Q.
Write rs := directRows data hb, B := installedDraw rs Q sites back.
For finite E, nonempty R, u : PoolReadout B a sites E and
basis : UpperBasis (PoolReadout.Basis a E), the theorem winnerAtDraw takes

* rep : T.Represents keys and messages : ∀ r m, msg r m ∈ D,
* agreement : DirectAgreement data hb Q sites back inside u,
* origin : UpperRows rs Q sites back (fun z => (u.index z).1) basis,

and gives AtDraw rs Q sites back inside.

Apply winnerEvidence to obtain issued evidence and inactive success on rs.
The cache evidence is directCache data with agreement. By cacheOfSupplier
using origin this gives locality. Apply cacheGrid to the issued evidence
with directScan data and the destinationAt, secretAt and commonCoins laws
of this very readout to obtain ReadoutGrid. Independently, ordering data
again with F₀ leaves it unchanged by orderedAfterCatalog. Thus orderedInactive
applied to inactive success provides InactiveOffers data, and orderedRanks
with agreement gives ReadoutRanks for exactly the cache evidence above.
Conclude by atReadout and rep.

This bypasses the stronger PaidOrderedInputs equality with a preselected
failure mask. No claim is made that agreement or origin is automatic for
an arbitrary readout. Both remain hypotheses on these exact rows.
