# Installed signing evidence on the paid rows (R.9.3.A, R.13.4.3)

The catalog condition in issuedEvidence_of_direct names routedRows.
The paid draw installs reachedTableBy D paidReceipt. There is no need
to identify these tables globally. The reader asks for the projection
of one reached key, precisely what CatalogProof.pack provides.

## Statement

Use the standard MemberTab instance for members of the ordinary draw.
Fix I, d, f, hb, Q, sites, back, inside as in paidInactiveSuccess.
Write F₀ := offerInputs I f, data := paidOrderedData d F₀ hb Q,
rs := directRows data hb and B := installedDraw rs Q sites back.

Define OfferMaskAtDraw I d f hb Q sites back inside as follows.
For every z : carrier rs Q sites × Half × Half, ok : B.usable z.1,
put t := indexAt rs Q sites back ⟨z.1,ok⟩, r := (rs t).signing,
w := runTrial rs Q sites back inside z, s := issuedSource data hb Q t.
For every n < w.N with w.Agree n, w.Active n, and IsSign w.p w.tree w.x n,
and m k es rel with Run w.p w.tree w.x n = ((Raw.sign m k,es),rel),
for every y with s.Reached D w m y, set mask := F (T.key t.val.1.1)
and p := w.place m y. Require

    r.accepted = BankHistory.acceptedAt mask ∧
    BankHistory.DispatchCuts w m r.pair y mask ∧
    p ∉ mask.leaf ∧ p.2 ∉ mask.branch ∧
    p.2.2 ∉ mask.suffix ∧ p.2.2.2 ∉ mask.top.

Then the desired implication is

    issuedEvidence_of_offer I d f hb Q sites back inside
      (messages : ∀ r m, msg r m ∈ D)
      (mask : OfferMaskAtDraw I d f hb Q sites back inside) :
      IssuedEvidence (paidOrderedRows d F₀ hb Q) Q sites back inside.

The mask premise is OPEN. Its domain includes all usable triples
with such a step. PaidOrderedInputs alone quantifies over marked visits
and cannot be substituted without a coverage argument.

## Proof

Fix z and ok. The selector is none by construction. For each step in
the statement obtain directScan and runMatch using bank inclusion and
messages. From activity, IsSign and this scan obtain activeTop.
ReturnChoice.Source.fitted with installedCoeff, point and salt
reflexivity now supplies s.Fits D w.

For the arguments of Signing.IssuedAt, combine this fit, the step
number and run equation, agreement, activity, output and kept fact
into s.Reached D w m y. Apply the mask premise. The four exclusions
give BankHistory.maskLive. Rewrite using the accepted equality,
then apply Signing.Match.maskOpening to obtain the opening equality.

For the pack equality, issuedSource_unchangedBy is reflexive, so this
same reached proof is also on issuedSource (orderedData d F₀) hb Q t.
By NonceOfferInputsIntegration2752 the term reachedStart_offer I d F₀
hb Q t has exactly the required ReachedStart type. Apply orderedCatalog
and project with CatalogProof.pack. This proves the other conjunct of
IssuedAt for the original rs and completes the implication.

This argument uses the reached-start part of R.9.3.A. The inactive
success proof in R.9.3.C consumes the same rows independently.
