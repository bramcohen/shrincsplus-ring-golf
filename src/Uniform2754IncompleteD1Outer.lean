import Uniform2754IncompleteD1Premium

namespace Uniform2754.D1.Packed
open Finset IncompleteRows
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option Elab.async false
set_option exponentiation.threshold 4096

variable {M : ℕ → ℚ≥0} {A : ℚ≥0} {q c n w : ℕ} {x : Prices}

/-- A count bill whose terms are covered by the packed price and marker fields. -/
inductive Terms (M : ℕ → ℚ≥0) (q c : ℕ) : ℕ → ℕ → ℚ≥0 → Prop
  | nil (w : ℕ) : Terms M q c 0 w 0
  | cons {n w : ℕ} {z rest : ℚ≥0} (lo : 5 ≤ w%16) (hi : w%16 ≤ 9)
      (cost : z ≤ premium M q c (((w%16:ℕ):ℚ≥0)/1000) *
        ((w/16%2^192:ℕ):ℚ≥0) * ((w/2^196%2^224:ℕ):ℚ≥0))
      (tail : Terms M q c n (w/2^420) rest) :
      Terms M q c (n+1) w (z+rest)

theorem Terms.bound {z : ℚ≥0} (h : Terms M q c n w z) (pos : 0 < A)
    (caps : Covers M A q c x) : z*A ≤ dots x n w := by
  induction h with
  | nil => simp [dots]
  | @cons n w z rest lo hi cost _ ih =>
    rw [dots,add_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    apply add_le_add _ ih
    refine (mul_le_mul_of_nonneg_right cost zero_le).trans ?_
    rw [mul_right_comm _ _ A,mul_right_comm _ _ A]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (caps.price pos lo hi) zero_le) zero_le

/-- The low moment field is the largest remaining count. -/
def Inputs (M : ℕ → ℚ≥0) (A : ℚ≥0) (q : ℕ) (F : ℕ → ℚ≥0) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | n+1, a, r =>
    M (n+2) * A ≤ ((a%2^352:ℕ):ℚ≥0) ∧
    Terms M q (n+2) (r%8) (r/8) (F (n+2)) ∧
    Inputs M A q F n (a/2^352) (r/2^(3+420*(r%8)))

variable {F : ℕ → ℚ≥0} {a r : ℕ}

theorem Inputs.bound (h : Inputs M A q F n a r) (pos : 0 < A)
    (caps : Covers M A q (n+2) x) :
    (∑ j ∈ range n, F (j+2)) * A ≤ loop n a r x := by
  induction n generalizing a r x with
  | zero => simp [loop]
  | succ n ih =>
    rw [Inputs] at h
    have next := caps.step h.1
    rw [sum_range_succ,add_comm,add_mul,loop]
    simp only [Nat.cast_add]
    exact add_le_add (h.2.1.bound pos next) (ih h.2.2 next)

theorem checked (lo : 1 ≤ q) (h : Inputs M A q F (q-1) a r) (pos : 0 < A) :
    (∑ j ∈ range (q-1), F (j+2)) * A ≤ loop (q-1) a r zero := by
  apply h.bound pos
  rw [show q-1+2 = q+1 by omega]
  exact initial _ _ _

#print axioms checked
end
end Uniform2754.D1.Packed
