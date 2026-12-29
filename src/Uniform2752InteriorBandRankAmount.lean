import Uniform2752InteriorBandListAmount
import Uniform2752InteriorBandRankAssign

/-! Sum histories directly from a unique label encoding and
the per-site comparison at their actual labels. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Rules
open Finset Labels
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι ρ Λ Ω : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ}

theorem amount_bound (r : Rules M I b Λ) (fallback : Λ) {H : ρ → ℚ} {P : ι → ℚ} (h : M.Hyp H P)
    (W : Finset Ω) (p : Ω → M.Plan I) (s : ∀ x, (p x).Sources)
    (basic : Ω → ι → ℚ) (pos : ∀ x ∈ W, ∀ y, 0 ≤ basic x y)
    (label : Ω → ι → Λ)
    (unique : ∀ x ∈ W, ∀ y ∈ W, (p x).terms = (p y).terms →
      (∀ j ∈ (p x).present, label x j = label y j) → x = y)
    (step : ∀ x ∈ W, ∀ A ⊆ (s x).heads, ∀ c, c = (s x).config A → ∀ hc : M.ok I c,
      ∀ y ∈ M.U I c, (if y ∈ A then 1 else basic x y) ≤ (r c hc).rate y (label x) (label x y)) :
    ∑ x ∈ W, (∏ t ∈ I, M.κ t ((p x).terms t)) *
      ∏ y ∈ (p x).present, ((s x).charge y + basic x y) ≤ (assign r fallback).amount := by
  exact list_bound (assign r fallback) fallback h W p s basic pos label unique
    (fun x hx A sub c eq hc => fits r fallback label x c hc A _
      (step x hx A sub c eq hc))

#print axioms amount_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Rules
