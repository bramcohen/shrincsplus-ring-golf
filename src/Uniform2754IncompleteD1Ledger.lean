import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

namespace Uniform2754.D1
open Finset

/-- Allowances in units of 10⁻⁸ µG, indexed by load minus one. -/
def allowance (i : Fin 28) : ℕ :=
  [0, 0, 0, 101, 2873, 19326, 110195, 483908, 1719830, 5373449,
   12467618, 24551427, 42483657, 66371358, 95328286, 153428202, 242921106,
   399100515, 616494394, 957262437, 1471110952, 1914110237, 2548002295,
   3674800034, 5366982131, 7696080504, 10086673669, 15437029922].getD i.val 0

theorem allowanceSum : (∑ i, allowance i) = 50812908426 := by decide +kernel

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
