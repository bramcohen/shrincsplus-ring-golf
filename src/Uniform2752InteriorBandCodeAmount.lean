import Uniform2752InteriorBandMatchPaid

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

theorem amount_by_code (a : M.Assignment I b Λ) {H : ρ → ℚ} {P : ι → ℚ} (h : M.Hyp H P)
    (W : Finset Ω) (p : Ω → M.Plan I) (s : ∀ x, (p x).Sources)
    (basic : Ω → ι → ℚ) (pos : ∀ x ∈ W, ∀ y, 0 ≤ basic x y)
    (code : ∀ c, Ω → Fin (a.order c).length → Λ)
    (inj : ∀ c, M.ok I c → Set.InjOn (code c)
      ↑(W.filter fun x => c ∈ (s x).heads.powerset.image (s x).config))
    (step : ∀ x ∈ W, ∀ A ⊆ (s x).heads, ∀ c, c = (s x).config A → ∀ hc : M.ok I c,
      a.FitsList c hc (code c x) A (basic x)) :
    ∑ x ∈ W, (∏ t ∈ I, M.κ t ((p x).terms t)) *
      ∏ y ∈ (p x).present, ((s x).charge y + basic x y) ≤ a.amount := by
  apply a.histories h W p s basic code inj
  intro x hx A sub
  have aux (c : ρ → Conf ι) (eq : c = (s x).config A) (hc : M.ok I c) :
      ∏ y ∈ M.U I c \ A, basic x y ≤ a.history c (code c x) :=
    a.nonheads hc _ A (basic x) (pos x hx)
      (step x hx A sub c eq hc)
  have res := aux _ rfl ((s x).valid sub)
  rw [(s x).sites] at res
  exact res

#print axioms amount_by_code
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Rules
