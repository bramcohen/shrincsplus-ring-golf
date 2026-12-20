import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Project a rank atom over the number of output centers. -/
namespace Uniform2754.CarrierAtom
open Polynomial Finset
noncomputable section

def atom (c d : ℚ) : ℚ[X] := C c + C d * X

theorem factorial_split (a k : ℕ) (hk : k ≤ a) :
    (1:ℚ)/k.factorial/(a-k).factorial = (a.choose k : ℚ)/a.factorial := by
  have h : (a.choose k : ℚ)*k.factorial*(a-k).factorial = a.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have ha : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hc : ((a-k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a-k)
  field_simp
  rw [← h]
  ring

theorem project (c d x y : ℚ) (a : ℕ) :
    (∑ k ∈ range (a+1), atom c d ^ k * atom x y ^ (a-k) *
        C ((1:ℚ)/k.factorial/(a-k).factorial)) =
    atom (c+x) (d+y) ^ a * C ((1:ℚ)/a.factorial) := by
  have eq : atom (c+x) (d+y) = atom c d + atom x y := by
    simp only [atom,map_add]
    ring
  rw [eq,add_pow,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [factorial_split a k (by simpa using hk)]
  rw [show (a.choose k:ℚ)/a.factorial =
    (a.choose k:ℚ)*(1/a.factorial) by ring,map_mul,map_natCast]
  ring

theorem atom_coeff (c d : ℚ) (a i : ℕ) (hi : i ≤ a) :
    ((atom c d)^a).coeff i = (a.choose i : ℚ) * d^i * c^(a-i) := by
  have eq : atom c d ^ a = ∑ k ∈ range (a+1),
      C ((a.choose k : ℚ)*d^k*c^(a-k)) * X^k := by
    rw [atom,add_comm,add_pow]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_pow,map_mul,map_pow,map_natCast]
    ring
  rw [eq,finsetSum_coeff,sum_eq_single_of_mem i (by simpa using hi),coeff_C_mul_X_pow,if_pos rfl]
  intro j _ ne
  rw [coeff_C_mul_X_pow,if_neg (by omega)]

theorem projected_coeff (c d x y : ℚ) (a i : ℕ) (hi : i ≤ a) :
    (∑ k ∈ range (a+1), (atom c d ^ k * atom x y ^ (a-k) *
        C ((1:ℚ)/k.factorial/(a-k).factorial)).coeff i) =
      (d+y)^i * (c+x)^(a-i) * (1/(i.factorial : ℚ)/(a-i).factorial) := by
  rw [← finsetSum_coeff,project,coeff_mul_C,atom_coeff _ _ _ _ hi,factorial_split a i hi]
  ring

#print axioms projected_coeff
end
end Uniform2754.CarrierAtom
