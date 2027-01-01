import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! One root of the matching bound with residual heads held fixed. -/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

def choice (base : Y → ℚ) (edge : X → Y → ℚ) (y : Y) : Option X → ℚ
  | none => base y
  | some x => edge x y

def factor (a : X → ℚ) : Option X → ℚ
  | none => 1
  | some x => a x

/-- Sum over assignments of distinct source sites to residual nonheads.
The acquisition bound is needed only for the allowed assignments. -/
theorem eliminate (S : Finset (Y → Option X)) (base : Y → ℚ)
    (edge : X → Y → ℚ) (a : X → ℚ) (H : ℚ) (cost : (Y → Option X) → ℚ)
    (hb : ∀ y, 0 ≤ base y) (hd : ∀ x y, 0 ≤ edge x y)
    (ha : ∀ x, 0 ≤ a x) (hh : 0 ≤ H)
    (select : ∀ f ∈ S, cost f ≤ H * ∏ y, factor a (f y)) :
    ∑ f ∈ S, cost f * ∏ y, choice base edge y (f y) ≤
      H * ∏ y, (base y + ∑ x, a x * edge x y) := by
  let r := fun y z => factor a z * choice base edge y z
  have ch (y : Y) (z : Option X) : 0 ≤ choice base edge y z := by
    cases z with
    | none => exact hb y
    | some x => exact hd x y
  have pos (y : Y) (z : Option X) : 0 ≤ r y z := by
    apply mul_nonneg _ (ch y z)
    cases z with
    | none => exact zero_le_one
    | some x => exact ha x
  have total (y : Y) : base y + ∑ x, a x * edge x y = ∑ z, r y z := by
    rw [Fintype.sum_option]
    simp [r,factor,choice]
  simp_rw [total]
  rw [Fintype.prod_sum,mul_sum]
  refine le_trans (b := ∑ f ∈ S, H * ∏ y, r y (f y)) ?_ ?_
  · refine sum_le_sum fun f hf => ?_
    simp only [r,prod_mul_distrib,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (select f hf) (prod_nonneg fun y _ => ch y _)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun f _ _ => mul_nonneg hh (prod_nonneg fun y _ => pos y _))

#print axioms eliminate
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
