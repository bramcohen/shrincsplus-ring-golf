import Uniform2752LargeSweepPrices
import Mathlib

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

def jointHeads (v : Root X) (P d : X → ℚ) : Prop :=
  ∀ R : Finset X, ∀ S ⊆ R,
    (∑ f ∈ matchings R with residual R f = S,
        acquire v.coeff P (tails f) * edges v.edge R f) ≤
      v.H * ∏ y ∈ R \ S, d y

theorem joint_step (v : Root X) (b P d : X → ℚ) (hb : ∀ x, 0 ≤ b x)
    (price : ∀ x, b x ≤ P x) (charge : jointHeads v P d) (R : Finset X) :
    v.step (plain b) R ≤ v.H * plain (fun y => b y + d y) R := by
  have map : ∀ f ∈ matchings R, residual R f ∈ R.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  refine (sum_le_sum fun f _ => insert_bound v b hb R f).trans ?_
  rw [← sum_fiberwise_of_maps_to map,plain,prod_add,mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hs := mul_le_mul_of_nonneg_right (charge R S (mem_powerset.mp hS))
    (show 0 ≤ ∏ y ∈ S, b y from prod_nonneg fun y _ => hb y)
  rw [mul_comm (∏ y ∈ S, b y),← mul_assoc]
  refine le_trans ?_ hs
  rw [sum_mul]
  refine sum_le_sum fun f hf => ?_
  rw [← edge_product,(mem_filter.mp hf).2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (acquire_mono v _ hb (fun _ _ x _ => price x))
      (edges_nonneg v R f)) (prod_nonneg fun y _ => hb y)

#print axioms joint_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
