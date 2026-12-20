import Uniform2754HighSourceOrderedEventOrdPinMandatory
import Uniform2754HighSourceOrderedEventOrdPinRunForced
import Uniform2754HighSourceOrderedEventOrdPinRunBudget
import Uniform2754HighSourceOrderedEventOrdPinShared

/-! Finite-layer certificate interface. The goal on smaller pin sets
pays for all runs remaining after the specified run has been removed.
The price at full cardinality is covered by a finite sum of colorings. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {α : Type} [DecidableEq α]
open RunChain ForestMass

theorem certify {β ι : Type} [DecidableEq β]
    {N : ℕ} (hn : 45 ≤ N) (R : ℕ → Slice) (b : ℕ → ℚ) (E : Field)
    (D : Finset Pin) (A : Finset β) (s : Finset ι)
    (F : ι → Finset Pin) (c : ι → Pin → β → ℝ) (goal : Finset Pin → ℝ)
    (he : ∀ t x, 0 ≤ E t x) (hb : ∀ t, 0 ≤ b t)
    (hr : ∀ i, 0 ≤ rawSolo R E i)
    (hc : ∀ j ∈ s, ∀ i, ∀ a ∈ A, 0 ≤ c j i a)
    (date : ∀ p ∈ D, p.1 ∈ Icc 10 45)
    (h0 : total R b (rawSolo R E) (Icc 10 45) ∅ ≤ goal ∅)
    (hs : ∀ U ⊆ D, U.card ≤ A.card → ∀ t x, (t,x) ∈ U →
      (∑ V ∈ (slice U t).powerset with x ∈ V,
        run R b (rawSolo R E) t V * goal (U \ lift t V)) ≤ goal U)
    (hp : ∀ U ∈ D.powersetCard A.card, goal U ≤
      ∑ j ∈ s, if F j ⊆ U then (∏ i ∈ U, colors A (c j i)).coeff A else 0) :
    (∑ U ∈ D.powersetCard A.card,
      Route.shared R E N U * Route.forced R b (rawSolo R E) N 36 U) ≤
      ∑ j ∈ s, ((Gates.mandatory R (F j)).forest R E (fun i => colors A (c j i)) N).coeff A := by
  refine Gates.color_bound N R D A s F c (Route.forced R b (rawSolo R E) N 36) he hc ?_
  intro U hU
  obtain ⟨hu,hk⟩ := mem_powersetCard.mp hU
  rw [forced_total R b _ (fun p h => date p (hu h)) hn]
  exact (total_le hb hr date goal h0 hs U hu hk.le).trans (hp U hU)

#print axioms certify
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
