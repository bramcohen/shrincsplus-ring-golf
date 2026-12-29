import Uniform2752InteriorBandMatchSum
import Uniform2752InteriorBandMatchExpand

/-! Reduce the sum of histories to the assignment bound. The
product at the unmatched sites is compared at the given label
prefix, with each matched head fixed by its own source. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Assignment
open Finset Labels
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {ι ρ Λ Ω : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (a : M.Assignment I b Λ)

theorem histories {H : ρ → ℚ} {P : ι → ℚ} (h : M.Hyp H P)
    (W : Finset Ω) (p : Ω → M.Plan I) (s : ∀ x, (p x).Sources)
    (basic : Ω → ι → ℚ)
    (code : ∀ c, Ω → Fin (a.order c).length → Λ)
    (inj : ∀ c, M.ok I c → Set.InjOn (code c)
      ↑(W.filter fun x => c ∈ (s x).heads.powerset.image (s x).config))
    (fit : ∀ x ∈ W, ∀ A ⊆ (s x).heads,
      ∏ y ∈ (p x).present \ A, basic x y ≤
        a.history ((s x).config A) (code ((s x).config A) x)) :
    ∑ x ∈ W, (∏ t ∈ I, M.κ t ((p x).terms t)) *
      ∏ y ∈ (p x).present, ((s x).charge y + basic x y) ≤ a.amount := by
  let allowed := fun x => (s x).heads.powerset.image (s x).config
  have ok (x : Ω) (_ : x ∈ W) (c : ρ → Conf ι) (hc : c ∈ allowed x) : M.ok I c := by
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    exact (s x).valid (mem_powerset.mp ha)
  refine le_trans ?_ (a.regroup h W allowed ok code inj)
  refine sum_le_sum fun x hx => ?_
  unfold allowed
  rw [(s x).expand,sum_image (s x).inject]
  refine sum_le_sum fun A ha => mul_le_mul_of_nonneg_left (fit x hx A (mem_powerset.mp ha)) ?_
  exact prod_nonneg fun t _ =>
    mul_nonneg (h.κ0 t _) (prod_nonneg fun _ _ => edge_nonneg h _ _)

#print axioms histories
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Assignment
