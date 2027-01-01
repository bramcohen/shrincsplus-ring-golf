# Winner evidence on the paid ordered draw (R.13.4.3)

Use the parameters of SignedRow.issuedEvidence_of_winnerReplay.
Set F₀ := offerInputs input f and d₀ := winnerData input d f hb Q.

For every member t, reachedReplay_offer gives
(issuedSource (paidOrderedData d F₀ hb Q) hb Q t).ReachedReplay D.
Drop the changed catalog by issuedSource_unchangedBy. Reapplying withCarry
to F₀ leaves the same start and higher fields. Thus reachedStart_offer
at F₀ supplies ReachedStart d F₀ hb Q t. Take orderedObservation and apply
ReachedObservation.replay with directFixed for orderedData d F₀ and the
defining packet equality.

Consequently issuedEvidence_winner requires just messages : ∀ r m, msg r m ∈ D
in addition to the displayed installation parameters. Apply
issuedEvidence_of_winnerReplay to the family just constructed. Moreover
winnerEvidence gives both IssuedEvidence (paidOrderedRows d₀ F₀ hb Q)
Q sites back inside and PaidInactiveSuccess d₀ F₀ hb Q sites back inside,
by paidInactiveSuccess on d₀ itself. Hence there is no need to transfer
a draw across two different catalogs or acceptance masks. This construction
chooses the accepted set. It makes no claim about a preassigned set, or
the remaining payment, size or draw obligations.
