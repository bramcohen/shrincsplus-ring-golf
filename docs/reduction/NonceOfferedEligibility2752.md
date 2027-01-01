# Eligibility for arbitrary direct rows (R.9.3.B)

Extract the eligibility step of NonceOfferObservation2752 at the
more general input rs = directRows d hb, with any DirectData d.
For an installed draw z with usability proof ok define

    t := indexAt rs Q sites back ⟨z.1, ok⟩
    w := runTrial rs Q sites back inside z.

Then for any place p,

    Offered w.sk w.h p →
      ∃ (x : Paid) v u, x.sk = w.sk ∧ x.h = w.h ∧ x.p = p ∧
        ReturnedOffer x v u ∧ EligiblePaid t.val.2.1.1 (ordinaryHash t) x.

The witness x is the original offered run. Its returned offer supplies
the launch and ring cut. As in the proof of directOptional, the direct
row's packet is definitionally the undo packet. The coefficient,
leaf identity and scheduled reads follow from the same installed
gate witness used in NonceOfferObservation2752. The last field uses
directFixed d hb Q t. Nothing in this proof reads the catalog, the
carry or any activity bit. Specialize d to paidOrderedData with
offerInputs to recover the exact existential used for R.9.3.C.

Receipt.At.eligiblePaid alone has an extra receipt requirement. The
new implication does not infer a receipt from a returned offer.
