import Uniform2752LargeSweepFresh
import Mathlib

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

variable {L : Type} [Fintype L] [DecidableEq L]

theorem basic_deduction (width s : ℕ) (D : Finset L) (a : L → ℚ)
    (zero : ∀ l ∈ D, a l = 0) (bound : ∀ l ∉ D, a l ≤ labelBudget width s) :
    (∑ l, a l) + (D.card : ℚ)/2048 ≤
      max ((Fintype.card L : ℚ)/2048) (Fintype.card L * freshRate width s) := by
  have h : (∑ l, if l ∈ D then (1/2048 : ℚ) else 0) = D.card / (2048 : ℚ) := by
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one_div]
  rw [← h,← sum_add_distrib,← total_budget (L := L)]
  refine sum_le_sum fun l _ => ?_
  by_cases hl : l ∈ D
  · rw [zero l hl,zero_add,if_pos hl]
    exact le_max_left _ _
  · rw [if_neg hl,add_zero]
    exact bound l hl

theorem deducted_price (width s p : ℕ) (D : Finset L) (a : L → ℚ)
    (exit incoming : ℚ)
    (zero : ∀ l ∈ D, a l = 0) (bound : ∀ l ∉ D, a l ≤ labelBudget width s)
    (budget : max ((Fintype.card L : ℚ)/2048) (Fintype.card L * freshRate width s) +
      exit + incoming ≤ p / (2048 : ℚ)) :
    (∑ l, a l) + exit + incoming ≤ ((p-D.card : ℕ) : ℚ)/2048 := by
  have h := basic_deduction width s D a zero bound
  have e : (p : ℚ) ≤ ((p-D.card : ℕ) : ℚ) + D.card := by
    exact_mod_cast (show p ≤ p-D.card+D.card by omega)
  linarith

#print axioms basic_deduction
#print axioms deducted_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
