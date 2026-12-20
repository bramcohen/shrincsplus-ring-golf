import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Uniform2754.WorkerAssign
open Finset Nat

/-- Ordered assignment coefficient for a width class with `m` selected names,
`l` of which return: `N^(m-l) * P^l / ((m-l)! * l!)`.  `N` is the number of fresh
sites per name and `P` the joint return fee. -/
def coeff (N P : ℚ) (m l : ℕ) : ℚ :=
  N ^ (m - l) * P ^ l / (((m - l).factorial : ℚ) * (l.factorial : ℚ))

/-- Total over all reuse patterns, as a function of the number `h` of names. -/
def total (N P : ℚ) (h : ℕ) : ℚ := ∑ l ∈ range (h + 1), coeff N P h l

theorem coeff_nonneg {N P : ℚ} (hN : 0 ≤ N) (hP : 0 ≤ P) (m l : ℕ) :
    0 ≤ coeff N P m l := by
  unfold coeff
  positivity

/-- Choosing which `l` of the `m` names return, ordered, costs `m!` times the coefficient. -/
theorem factorial_mul_coeff (N P : ℚ) {m l : ℕ} (hl : l ≤ m) :
    (m.factorial : ℚ) * coeff N P m l = (m.choose l : ℚ) * (N ^ (m - l) * P ^ l) := by
  unfold coeff
  have h := Nat.choose_mul_factorial_mul_factorial hl
  have hm : (m.factorial : ℚ) = (m.choose l : ℚ) * ((l.factorial : ℚ) * ((m - l).factorial : ℚ)) := by
    rw [← h]; push_cast; ring
  have a : ((m - l).factorial : ℚ) ≠ 0 := by positivity
  have b : (l.factorial : ℚ) ≠ 0 := by positivity
  rw [hm]
  field_simp

/-- The interface used with `landingCeiling`: `total * h! = (N + P)^h`. -/
theorem total_mul_factorial (N P : ℚ) (h : ℕ) :
    total N P h * (h.factorial : ℚ) = (N + P) ^ h := by
  unfold total
  rw [Finset.sum_mul, add_comm N P, add_pow]
  apply sum_congr rfl
  intro l hl
  have hl' : l ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hl)
  have := factorial_mul_coeff N P hl'
  rw [mul_comm, this]
  ring

theorem total_nonneg {N P : ℚ} (hN : 0 ≤ N) (hP : 0 ≤ P) (h : ℕ) : 0 ≤ total N P h :=
  sum_nonneg fun l _ => coeff_nonneg hN hP h l

/-- `total` is the explicit constant `C h = (N + P)^h / h!`. -/
theorem total_eq (N P : ℚ) (h : ℕ) : total N P h = (N + P) ^ h / (h.factorial : ℚ) := by
  have : (h.factorial : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff this]
  exact total_mul_factorial N P h

/-- Monotone in both fees, so a stored upper bound may replace the exact value. -/
theorem total_mono {N N' P P' : ℚ} (hN : 0 ≤ N) (hP : 0 ≤ P) (a : N ≤ N') (b : P ≤ P') (h : ℕ) :
    total N P h ≤ total N' P' h := by
  rw [total_eq, total_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith) h

#print axioms total_mul_factorial
#print axioms total_mono
end Uniform2754.WorkerAssign
