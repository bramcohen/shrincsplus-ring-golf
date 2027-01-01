# Owner progress audit

Paper review of 96227071a8 and Carbon3OwnerWalkLive at 705ff9f507,
with the separate seek/tip and pair contracts at 446e5739a3 and 810c4da2c8.
Figures below are exact from definitions and arithmetic.

* SOUND — walk_of_edges. Fix fs,p,s,t₀ and both input proofs before
  choosing LiveAt. In follow, finish already has Returned. A step pays
  blocks and work by Spend and has positive ticket fuel. Spend.decrease
  gives strictly smaller natural fuel even if the machine state recurs.
  Bind the segment to either an immediate return or the induction hypothesis.
  At fuel zero only finish is possible. The supported heights and room
  supply the final weakening. No progress of a hash value is needed.
* SOUND — tip entry. With st : Start ... s t₀, put
  h := OwnerStart.tip_inputs st.search. Pass h.1 and h.2.1 to edge_tip.
  They are Table t₀ and degree t₀ k ≤ 7 for k < 2. Both refer to the
  fixed entry, even on a later visit. Neither requires reconstruction
  from the current heap. The paper's tip reserve arithmetic also checks:
  2630 + 700 - 1838 - (106 - 45) = 1431.
* SOUND given the complete edge contracts — unpack LiveAt and split Cut.
  rootFresh and rootPending use fresh and pending. For back, At gives
  r ≥ 1, so use root at 1 and deep at r ≥ 2. Seek, tip, down and scan
  take their corresponding rules. Pair splits at r < 4 versus 4 ≤ r.
  Only atOffer gets OfferRegs. Split count zero versus nonzero there,
  requiring a paid edge covering every callback outcome in the latter case.
* UNCLEAR as a completed concrete derivation. At 96227071a8 the offer
  file has edge_offer_empty and offer_selected. The latter needs Done
  and Back and returns SelectedReturn, so it cannot itself dispatch a
  nonempty offer. Supply CERT.8.2.4.6 and initial LiveAt (CERT.8.2.3.4)
  and integrate the separate edges. Carbon's OwnerPoint argument needs
  translation to Cut, including the indexed pointer clause of back at
  r = 1. This review does not certify all physical invariant updates.
