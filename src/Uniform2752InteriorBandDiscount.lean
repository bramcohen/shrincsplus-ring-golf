import Uniform2752InteriorFoldRootElim
import Uniform2752InteriorFoldRootDeduct

/-! Transfer all root selection inequalities to discounted site prices.
The reduction applies separately to each subset of outgoing heads,
including the empty subset. -/

namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset RootDeduct
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι ρ : Type} [Fintype ι] [LinearOrder ρ]
  {M : Model ι ρ} {H H' : ρ → ℚ} {P Q : ι → ℚ}

omit [Fintype ι] [LinearOrder ρ] in
private theorem normalize (T : Finset (Finset ι)) (K : Finset ι → ℚ) (p : ι → ℚ) (B : ℚ) :
    (∑ m ∈ T, K m * ∏ s ∈ m, p s / B) =
      ∑ m ∈ T, (K m / B ^ m.card) * ∏ s ∈ m, p s := by
  refine sum_congr rfl fun m _ => ?_
  rw [prod_div_distrib,prod_const]
  ring

/-- For an ordinary root, one discounted site suffices on each
nonzero monomial. A zero maximum needs no division. -/
def Discount (M : Model ι ρ) (H H' : ρ → ℚ) (P Q : ι → ℚ) (t : ρ) : Prop :=
  H t ≤ H' t ∨ ∃ cap d : ℚ, 0 ≤ cap ∧ 0 ≤ d ∧
    (∀ m ∈ M.Mon t, ∀ s ∈ m, P s ≤ cap) ∧
    (∀ m ∈ M.Mon t, M.κ t m ≠ 0 → ∃ s ∈ m, Q s ≤ pos (P s - d)) ∧
    (if cap = 0 then 0 else H t * (pos (cap - d) / cap)) ≤ H' t

theorem Hyp.discount (h : M.Hyp H P) (q0 : ∀ s, 0 ≤ Q s) (le : ∀ s, Q s ≤ P s)
    (drop : ∀ t, M.Discount H H' P Q t) : M.Hyp H' Q := by
  refine ⟨h.B0,h.κ0,h.δ0,h.a0,h.Y0,h.mon,?_⟩
  intro t J sub
  have a0 : 0 ≤ ∏ x ∈ J, M.a x := prod_nonneg fun x _ => h.a0 x
  have orig := h.sel t J sub
  rw [normalize] at orig ⊢
  let T := (M.Mon t).filter fun m => J ⊆ m
  let coef := fun m : Finset ι => M.κ t m / M.B ^ m.card
  have c0 : ∀ m ∈ T, 0 ≤ coef m :=
    fun m _ => div_nonneg (h.κ0 t m) (pow_nonneg h.B0.le _)
  rcases drop t with same|⟨cap,d,hcap,hd,bound,one,price⟩
  · refine le_trans ?_ (orig.trans (mul_le_mul_of_nonneg_right same a0))
    exact sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
      (prod_le_prod (fun s _ => q0 s) (fun s _ => le s)) (c0 m hm)
  have support : ∀ m ∈ T, coef m ≠ 0 → ∃ s ∈ m, Q s ≤ pos (P s - d) := by
    intro m hm nz
    exact one m (mem_filter.mp hm).1 (fun z => nz (by simp [coef,z]))
  have pp : ∀ m ∈ T, ∀ s ∈ m, P s ≤ cap := fun m hm => bound m (mem_filter.mp hm).1
  rcases hcap.eq_or_lt with z|positive
  · subst cap
    have zero := deduct_zero T coef id P (fun _ => Q) pp (fun _ _ s _ => le s)
      (fun _ _ s _ => q0 s) (fun m hm nz => by
        obtain ⟨s,hs,_⟩ := support m hm nz
        exact ⟨s,hs⟩)
    rw [if_pos rfl] at price
    exact zero.le.trans (mul_nonneg price a0)
  · rw [if_neg positive.ne'] at price
    refine deduct_charge T coef id P (fun _ => Q) positive hd c0
      (fun _ _ s _ => (q0 s).trans (le s)) pp (fun _ _ s _ => q0 s)
      (fun _ _ s _ => le s) support orig ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right price a0

#print axioms Hyp.discount
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
