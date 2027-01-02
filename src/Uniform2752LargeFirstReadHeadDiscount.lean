import Uniform2752LargeFirstReadHeadSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

theorem direct_bound (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y)
    (S A : Finset X) (a d : X → ℚ) (ha : ∀ x, 1 ≤ a x)
    (cap : ∀ y ∈ S, ∑ x ∈ A, e x y / a x ≤ d y) :
    assignCost e S A ≤ (∏ x ∈ A, a x) * ∏ y ∈ S, d y := by
  let edge := fun (y : ↥S) x => e x y.val / a x
  have pos (x : X) : 0 < a x := lt_of_lt_of_le zero_lt_one (ha x)
  have en (y : ↥S) (x : X) : 0 ≤ edge y x := div_nonneg (nn _ _) (pos _).le
  have paid (f : ↥S → X) (hf : f ∈ injections S A) :
      ∏ y, e (f y) y.val ≤ (∏ x ∈ A, a x) * ∏ y, edge y (f y) := by
    obtain ⟨inj,mem⟩ := (mem_filter.mp hf).2
    have sub : univ.image f ⊆ A := image_subset_iff.mpr (fun y _ => mem y)
    have pay : (∏ y, a (f y)) ≤ ∏ x ∈ A, a x := by
      rw [← prod_image inj.injOn]
      exact prod_le_prod_of_subset_of_one_le sub (fun x _ => (pos x).le) (fun x _ _ => ha x)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right pay
      (prod_nonneg fun y _ => en y _))
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun y _ => (mul_div_cancel₀ _ (pos _).ne').symm
  refine (sum_le_sum paid).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => (pos _).le)
  have sub : injections S A ⊆ Fintype.piFinset (fun _ : ↥S => A) :=
    fun _ hf => Fintype.mem_piFinset.mpr (mem_filter.mp hf).2.2
  refine (sum_le_sum_of_subset_of_nonneg sub fun f _ _ =>
    prod_nonneg fun y _ => en y _).trans ?_
  rw [← prod_univ_sum (fun _ : ↥S => A) edge,← prod_attach S]
  exact prod_le_prod (fun y _ => sum_nonneg fun x _ => en y x) (fun y _ => cap _ y.property)

#print axioms direct_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
