import Uniform2752QuietSlots
import Uniform2752QuietMoment
import Uniform2752QuietFeeSum
import Uniform2752QuietCover
import Uniform2752FinalPModelTermV2

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the sum of the guard fee over `witnessSupport` from the slot rows.
Statement first. `witness_sum_le`: for a witness `w : WitnessV2 k q j` whose second members have active pairs, masses `M c h` and
rates `a c h`, `qq c h` for each prefix choice `c ∈ choiceSet k w`, if every `slotSet k w c h` has at most `M c h` elements and
`Bounds` of the time-44 site distribution at the guard site `(fromRoute (coreWord k w.1)).site 44` with rates `(a c h, qq c h)`
(the rows `quiet_row`, `pinned_row`, `pair_row_fst`, `pair_row_snd` and `terminalBounds`), then for `0 ≤ θ`
`∑ x ∈ witnessSupport k w, (guardLaw (Fin q)).ev (fun u => Moment.fee θ ((guardData (routeOf k ∘ x)).g (coreWord k w.1) u)) ≤
  ∑ c ∈ choiceSet k w, (∏ h, M c h) * (if θ = 0 then packedOne (a c) (qq c) else packedPair (a c) (qq c) / (4 * θ))`.
Proof: `cover_sum_le` over `support_cover`, then per choice `moment_sum_le` (first and second moments) and `fee_sum_le`.
The hypotheses are jointly satisfiable (for example `q = 0`). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact PhysicalRanks
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
noncomputable section

theorem witness_sum_le (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j)
    (hsnd : ∀ (h : Fin q) (m : Fin 4), w.2.2.1 h = SlotModeV2.pairSnd m → m ∈ activePairSlots w)
    (M a qq : (Fin 4 → Reentry.Prefix4 k) → Fin q → ℚ) (θ : ℚ) (hθ : 0 ≤ θ)
    (hM : ∀ c ∈ choiceSet k w, ∀ h, ((slotSet k w c h).card : ℚ) ≤ M c h)
    (hb : ∀ c ∈ choiceSet k w, ∀ h,
      Bounds ((fromRoute (Reentry.coreWord k w.1)).site 44)
        (distribution (Reentry.routeOf k) (slotSet k w c h) (M c h)
          ((fromRoute (Reentry.coreWord k w.1)).site 44)) (a c h) (qq c h)) :
    ∑ x ∈ witnessSupport k w, (Reentry.guardLaw (Fin q)).ev (fun u =>
        Moment.fee θ ((Reentry.guardData (Reentry.routeOf k ∘ x)).g (Reentry.coreWord k w.1) u)) ≤
      ∑ c ∈ choiceSet k w, (∏ h, M c h) *
        (if θ = 0 then packedOne (a c) (qq c) else packedPair (a c) (qq c) / (4 * θ)) := by
  have hnn : ∀ x : Fin q → Reentry.Core k, 0 ≤ (Reentry.guardLaw (Fin q)).ev (fun u =>
      Moment.fee θ ((Reentry.guardData (Reentry.routeOf k ∘ x)).g (Reentry.coreWord k w.1) u)) := by
    intro x
    unfold Short2755.Primary.RateAudit.Law.ev
    exact sum_nonneg fun u _ => mul_nonneg ((Reentry.guardLaw (Fin q)).pos u)
      (fee_nonneg_of_nonneg hθ ((Reentry.guardData (Reentry.routeOf k ∘ x)).obs _ u))
  refine (cover_sum_le (witnessSupport k w) (choiceSet k w)
    (fun c => Fintype.piFinset (slotSet k w c)) _ hnn (support_cover k w hsnd)).trans ?_
  refine sum_le_sum fun c hc => ?_
  have hm1 := moment_sum_le (Reentry.routeOf k) (slotSet k w c) (M c)
    ((fromRoute (Reentry.coreWord k w.1)).site 44) (a c) (qq c) (hM c hc) (hb c hc) false
  have hm2 := moment_sum_le (Reentry.routeOf k) (slotSet k w c) (M c)
    ((fromRoute (Reentry.coreWord k w.1)).site 44) (a c) (qq c) (hM c hc) (hb c hc) true
  have hA : ∑ x ∈ Fintype.piFinset (slotSet k w c),
      (Reentry.guardData (Reentry.routeOf k ∘ x)).m (Reentry.coreWord k w.1) ≤
      (∏ h, M c h) * packedOne (a c) (qq c) := by
    have h1 : ∑ x ∈ Fintype.piFinset (slotSet k w c),
        momentAt ((fromRoute (Reentry.coreWord k w.1)).site 44) (sitesOf (Reentry.routeOf k) x) 1 ≤
        (∏ h, M c h) * packedOne (a c) (qq c) := by
      simpa using hm1
    exact h1
  have hB : ∑ x ∈ Fintype.piFinset (slotSet k w c),
      (Reentry.guardData (Reentry.routeOf k ∘ x)).second (Reentry.coreWord k w.1) ≤
      (∏ h, M c h) * packedPair (a c) (qq c) := by
    have h2 : ∑ x ∈ Fintype.piFinset (slotSet k w c),
        momentAt ((fromRoute (Reentry.coreWord k w.1)).site 44) (sitesOf (Reentry.routeOf k) x) 2 ≤
        (∏ h, M c h) * packedPair (a c) (qq c) := by
      simpa using hm2
    exact h2
  have hf := fee_sum_le (Reentry.routeOf k) (Fintype.piFinset (slotSet k w c))
    (Reentry.coreWord k w.1) θ hθ _ _ hA hB
  refine hf.trans (le_of_eq ?_)
  by_cases h0 : θ = 0
  · simp [h0]
  · simp only [if_neg h0]
    ring

#print axioms witness_sum_le
end
end Uniform2754.ChainDetailed.Product
