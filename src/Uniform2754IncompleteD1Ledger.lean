import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

namespace Uniform2754.D1
open Finset

/-- Allowances in units of 10⁻⁸ µG, indexed by load minus one. -/
def allowance (i : Fin 28) : ℕ :=
  [0, 0, 0, 940, 8659, 54837, 257979,
   958605, 2783412, 7206367, 14519681, 28267189, 48997580, 81448295,
   129962431, 224006514, 332998443, 496609884, 696147215, 1009636086, 1526262320,
   1897350803, 2475112517, 3602393664, 5273457092, 7531780983, 9863181198, 15515706937].getD i.val 0

theorem allowanceSum : (∑ i, allowance i) = 50759109631 := by decide +kernel

theorem total (v : Fin 28 → ℚ) (items : ∀ i, v i ≤ (allowance i : ℚ) / 10^8) :
    (∑ i, v i) ≤ 50813 / 100 := by
  refine (sum_le_sum (fun i _ => items i)).trans ?_
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, allowanceSum]
  norm_num

/-- Each entry includes the common price and the conversion to µG. -/
theorem ofCells (charge : Fin 28 → Fin 44 → Fin 3 → ℚ)
    (cells : Fin 28 → Fin 44 → Fin 3 → ℕ)
    (check : ∀ i j k, charge i j k * 10^6 ≤ (cells i j k : ℚ) / 10^8)
    (fits : ∀ i, ∑ j, ∑ k, cells i j k ≤ allowance i) :
    (∑ i, (∑ j, ∑ k, charge i j k) * 10^6) ≤ 50813 / 100 := by
  apply total
  intro i
  simp only [sum_mul]
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => check i j k) ?_
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fits i) (by norm_num)

#print axioms ofCells
#print axioms allowanceSum
#print axioms total
end Uniform2754.D1
