# Radius tickets on the checked counter

Use Reuse.Later.Six from Uniform2754BlockFold at cee444f0a.
The old reach_bill is a valid implication. Its universal price
hypothesis is too strong whenever an interior ticket has a positive
coefficient. For p=2, b=5 and countStage reads W (7−(5+1)) = W 1.
Fix W 0 and W 6 and fill W 1 with a constant N. Its contribution
is linear in N by lineCost. Even one positive coefficient, say c,
breaks a fixed bound B for N > B/c. Reach does not constrain the
independently quantified W. No claim about zero coefficients is needed.

Use the corrected statement from the census review.

```lean
theorem chain_bill {q : ℕ} {Z : WideFinal.SmallLane.Panel}
    (ok : WideFinal.SmallLane.Prices q Z) (t : Fin 28) (hq : q = t.val + 1)
    (lo : 3 ≤ q) (hi : q ≤ 6)
    {V : Fin 3 → CountFee} (cert : ∀ i, TaggedOK.ReadyEnd q Z (V i))
    (W : Fin 3 → Counter) (h0 : ∀ i, W i 0 = V i)
    (chain : ∀ i, Chain (Event.width i) q [6,5,4,3,2,1] (W i))
    (H : Thresholds) (v : Fin 3 → Fin 8 → ℕ)
    (price_le : ∀ i (p : Fin 8),
      scaled t (H i t).1 (H i t).2 i (W i) (firstPrice (V i)) p.val ≤
        (v i p : ℚ) / 10^9) :
    (∑ p ∈ range 8, subtotal grid H t p) ≤ ∑ i, ∑ p, ((v i p : ℚ) / 10^9)
```

Apply TaggedOK.readyInvoice with W i, h0 i and cert i. For each m<6,
the m-th list element is 6−m by six cases. Transport along hq
and pair the result with price_le i in WidthBound. TaggedOK.bill
retains the direct launch at p=0, all intermediate stages and root
at p=7. Leave the physical first step and its tags intact.

## Production budget

Use the earlier proofs paidJoinedThree, paidJoinedFourOnce and
FiveCandidate.paidJoinedFive. Add the three fiveReference entries
5, 763, 19844 to their respective increments 350957695, 54625308,
976915953 in billionths. The results are 350957700, 54626071,
976935797, exactly the three small RetainRefinedCaps2752.ticks.
Use the stronger once-only Four receipt. For q≥6 take the actual
loadCuts S t of RetainLoadStructure2752. Apply loadStructure under
both Check and ready at t.val≥19, then refinedSubtotal with the three
fastScore bounds at those cuts. Do not project the tags.

This yields joined t ≤ refinedCap t whenever 2 ≤ t.val. The ticks
sum to 114847216979 by closed kernel evaluation, agreeing with
refinedSum. Pass them to retained_of_ceilings_from_two_at with the
same GridInvoice.Accepted grid K Y and Current. The conclusion is
the original retainedAt bound with GridInvoice.charge grid K Y,
114847216979/10^9 and 123/1000. No increase over the refined bill.
The common total is conditional on the high score and routing checks.
The small counter lemma is independently useful for alternate checks.
