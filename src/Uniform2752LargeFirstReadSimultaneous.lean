import Uniform2752LargeSweepFlat

/-! RetainedContact2752 §6. Group injective donations by the
set of requests left unmatched. The first-root estimate is a
joint bound for the complementary set of named heads. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {X : Type} [Fintype X] [DecidableEq X]

def Root.simultaneous (v : Root X) (b inc : X → ℚ) :=
  ∀ R : Finset X, ∀ T ∈ R.powerset,
    (∑ f ∈ matchings R with residual R f = T,
       acquire v.coeff b (tails f) * edges v.edge R f) ≤
      v.H * ∏ y ∈ R \ T, inc y

theorem Root.joint_step (v : Root X) (b inc : X → ℚ) (hb : ∀ x, 0 ≤ b x)
    (check : v.simultaneous b inc) (R : Finset X) :
    v.step (plain b) R ≤ v.H * plain (fun x => b x + inc x) R := by
  refine (sum_le_sum fun f _ => insert_bound v b hb R f).trans ?_
  have sub (f) (_ : f ∈ matchings R) : residual R f ∈ R.powerset :=
    mem_powerset.mpr (filter_subset _ _)
  rw [← sum_fiberwise_of_maps_to sub,plain,prod_add,mul_sum]
  refine sum_le_sum fun T hT => ?_
  have le := mul_le_mul_of_nonneg_left (check R T hT)
    (prod_nonneg (s := T) fun x _ => hb x)
  rw [mul_left_comm _ v.H,mul_sum] at le
  refine le_of_eq_of_le (sum_congr rfl ?_) le
  intro f hf
  rw [← edge_product,(mem_filter.mp hf).2]
  ac_rfl

#print axioms Root.joint_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
