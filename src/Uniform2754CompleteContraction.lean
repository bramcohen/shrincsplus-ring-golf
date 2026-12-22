import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
open Finset
set_option maxHeartbeats 800000

/-- Put the r prescribed owners in distinct slots and fill the remaining slots.
The factorial cancels the one already included in the degree rate. -/
theorem placements {r h : ℕ} (n : ℕ) (hr : r ≤ h) :
    h.descFactorial r * (n-r).descFactorial (h-r) =
      h.factorial * (n-r).choose (h-r) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose (n-r)]
  rw [← mul_assoc, mul_comm (h.descFactorial r), Nat.factorial_mul_descFactorial hr]

/-- Scaled to a common denominator Q * L^n, where L is the point denominator. -/
def numerator (n r L : ℕ) (G : ℕ → ℕ) : ℕ :=
  ∑ h ∈ Icc r n, (n-r).choose (h-r) * G h * L^(n-h)

def contraction (n r L : ℕ) (F : ℕ → ℚ) : ℚ :=
  ∑ h ∈ Icc r n, (h.descFactorial r : ℚ) * ((n-r).descFactorial (h-r) : ℚ) *
    (F h / h.factorial) / (L : ℚ)^h

theorem contraction_bound (n r L Q : ℕ) (F : ℕ → ℚ) (G : ℕ → ℕ)
    (hl : 0 < L) (hq : 0 < Q) (cap : ∀ h ≤ n, F h ≤ (G h : ℚ) / Q) :
    contraction n r L F ≤ (numerator n r L G : ℚ) / ((Q : ℚ) * (L : ℚ)^n) := by
  unfold contraction numerator
  rw [Nat.cast_sum, sum_div]
  refine sum_le_sum fun h hh => ?_
  obtain ⟨hr,hn⟩ := mem_Icc.mp hh
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (cap h hn) (by positivity)) (by positivity))
    (by positivity)).trans_eq ?_
  rw [← Nat.cast_mul, placements n hr, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  rw [show (L : ℚ)^n = (L : ℚ)^h * (L : ℚ)^(n-h) by
    rw [← pow_add, Nat.add_sub_of_le hn]]
  field_simp

#print axioms contraction_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
