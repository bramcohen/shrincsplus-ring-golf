import Uniform2752InteriorBandMatchHistory

/-! A configuration records every chosen monomial. Its site order
therefore recovers every label needed to reconstruct the history. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Assignment
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι ρ Λ Ω : Type} [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (a : M.Assignment I b Λ)

def encode (fallback : Λ) (label : Ω → ι → Λ) (c : ρ → Conf ι) (x : Ω)
    (i : Fin (a.order c).length) : Λ :=
  if h : M.ok I c then label x (a.site c h i).val else fallback

theorem encode_inj (W : Finset Ω) (p : Ω → M.Plan I) (s : ∀ x, (p x).Sources)
    (fallback : Λ) (label : Ω → ι → Λ)
    (unique : ∀ x ∈ W, ∀ y ∈ W, (p x).terms = (p y).terms →
      (∀ j ∈ (p x).present, label x j = label y j) → x = y)
    (c : ρ → Conf ι) (hc : M.ok I c) :
    Set.InjOn (a.encode fallback label c)
      ↑(W.filter fun x => c ∈ (s x).heads.powerset.image (s x).config) := by
  intro x hx y hy eq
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
  simp only [encode,dif_pos hc,hi] at e
  exact e

#print axioms encode_inj
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Assignment
