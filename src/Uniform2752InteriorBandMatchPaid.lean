import Uniform2752InteriorBandMatchList
import Uniform2752InteriorBandMatchCode

/-! The sum over labeled histories is paid by the root model,
using the actual order at each configuration. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Assignment
open Finset Labels
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {ι ρ Λ Ω : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (a : M.Assignment I b Λ)

omit [Fintype ι] in
def FitsList (c : ρ → Conf ι) (hc : M.ok I c) (l : Fin (a.order c).length → Λ)
    (A : Finset ι) (f : ι → ℚ) : Prop :=
  ∀ i : Fin (a.order c).length,
    (if (a.site c hc i).val ∈ A then 1 else f (a.site c hc i).val) ≤
      (a.order c).w i.val (pre l i.val i.isLt.le) (l i)

theorem paid {H : ρ → ℚ} {P : ι → ℚ} (h : M.Hyp H P)
    (W : Finset Ω) (p : Ω → M.Plan I) (s : ∀ x, (p x).Sources)
    (basic : Ω → ι → ℚ) (pos : ∀ x ∈ W, ∀ y, 0 ≤ basic x y)
    (q0 : 0 < Fintype.card Λ) (code : ∀ c, Ω → Fin (a.order c).length → Λ)
    (inj : ∀ c, M.ok I c → Set.InjOn (code c)
      ↑(W.filter fun x => c ∈ (s x).heads.powerset.image (s x).config))
    (step : ∀ x ∈ W, ∀ A ⊆ (s x).heads, ∀ c, c = (s x).config A → ∀ hc : M.ok I c,
      FitsList a c hc (code c x) A (basic x)) :
    ∑ x ∈ W, (∏ t ∈ I, M.κ t ((p x).terms t)) *
      ∏ y ∈ (p x).present, ((s x).charge y + basic x y) ≤ M.total I b := by
  apply le_trans _ (a.compare q0 h)
  apply a.histories h W p s basic code inj
  intro x hx A sub
  have general (c : ρ → Conf ι) (eq : c = (s x).config A) (hc : M.ok I c) :
      ∏ y ∈ M.U I c \ A, basic x y ≤ a.history c (code c x) :=
    a.nonheads hc (code c x) A (basic x) (pos x hx) (step x hx A sub c eq hc)
  have result := general _ rfl ((s x).valid sub)
  rw [(s x).sites] at result
  exact result

#print axioms paid
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Assignment
