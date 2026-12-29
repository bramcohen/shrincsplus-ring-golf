import Uniform2752InteriorBandCodeAmount

/-! Sum histories directly from a unique label encoding and
the per-site comparison at their actual labels. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Rules
open Finset Labels
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {ι ρ Λ Ω : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ}

theorem list_bound (a : M.Assignment I b Λ) (fallback : Λ) {H : ρ → ℚ} {P : ι → ℚ} (h : M.Hyp H P)
    (W : Finset Ω) (p : Ω → M.Plan I) (s : ∀ x, (p x).Sources)
    (basic : Ω → ι → ℚ) (pos : ∀ x ∈ W, ∀ y, 0 ≤ basic x y)
    (label : Ω → ι → Λ)
    (unique : ∀ x ∈ W, ∀ y ∈ W, (p x).terms = (p y).terms →
      (∀ j ∈ (p x).present, label x j = label y j) → x = y)
    (step : ∀ x ∈ W, ∀ A ⊆ (s x).heads, ∀ c, c = (s x).config A → ∀ hc : M.ok I c,
      a.FitsList c hc (a.encode fallback label c x) A (basic x)) :
    ∑ x ∈ W, (∏ t ∈ I, M.κ t ((p x).terms t)) *
      ∏ y ∈ (p x).present, ((s x).charge y + basic x y) ≤ a.amount := by
  refine amount_by_code a h W p s basic pos (a.encode fallback label) ?_ step
  · intro c hc x hx y hy eq
    obtain ⟨wx,px⟩ := mem_filter.mp hx
    obtain ⟨wy,py⟩ := mem_filter.mp hy
    obtain ⟨A,_,ea⟩ := mem_image.mp px
    obtain ⟨B,_,eb⟩ := mem_image.mp py
    apply unique x wx y wy
    · exact funext fun t => congrArg Prod.fst (congrFun (ea.trans eb.symm) t)
    intro j hj
    have mem : j ∈ M.U I c := by rw [← ea]; exact hj
    obtain ⟨i,hi⟩ := (a.site c hc).surjective ⟨j,mem⟩
    have e := congrFun eq i
    simp only [Assignment.encode,dif_pos hc,hi] at e
    exact e

#print axioms list_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Rules
