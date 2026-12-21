import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cost at every centered count above five follows from five
shift comparisons on one thinning row and a geometric continuation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

def thin (φ : ℚ) (v : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, c => v c
  | k+1, c => (φ * thin φ v k c + thin φ v k (c+1)) / 2

variable {φ r R : ℚ} {v : ℕ → ℚ}

theorem thin_nn (p : 0 ≤ φ) (h : ∀ i, 0 ≤ v i) (k c : ℕ) :
    0 ≤ thin φ v k c := by
  induction k generalizing c with
  | zero => exact h c
  | succ k ih =>
    rw [thin]
    exact div_nonneg (add_nonneg (mul_nonneg p (ih _)) (ih _)) (by norm_num)

theorem thin_shift (p : 0 ≤ φ) (k a : ℕ)
    (h : ∀ c ≥ a, v (c+1) ≤ r * v c) (c : ℕ) (ha : a ≤ c) :
    thin φ v k (c+1) ≤ r * thin φ v k c := by
  induction k generalizing c with
  | zero => exact h c ha
  | succ k ih =>
    rw [thin]
    conv_rhs => rw [thin]
    refine le_trans (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (ih c ha) p) (ih (c+1) (by omega))) (by norm_num : (0:ℚ) ≤ 2)) ?_
    exact le_of_eq (by ring)

structure Growth (φ r : ℚ) (v : ℕ → ℚ) : Prop where
  tail : ∀ c ≥ 5, v (c+1) ≤ r * v c
  low : ∀ c < 5, thin φ v 5 (c+1) ≤ r * thin φ v 5 c

theorem Growth.shift (h : Growth φ r v) (p : 0 ≤ φ) (k : ℕ) (hk : 5 ≤ k) (c : ℕ) :
    thin φ v k (c+1) ≤ r * thin φ v k c := by
  have atFive : ∀ c ≥ 0, thin φ v 5 (c+1) ≤ r * thin φ v 5 c := by
    intro i _
    by_cases e : i < 5
    · exact h.low i e
    exact thin_shift p 5 5 h.tail i (by omega)
  induction k, hk using Nat.le_induction generalizing c with
  | base => exact atFive c (Nat.zero_le _)
  | succ k _ ih =>
    rw [thin]
    conv_rhs => rw [thin]
    refine le_trans (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (ih c) p) (ih (c+1))) (by norm_num : (0:ℚ) ≤ 2)) ?_
    exact le_of_eq (by ring)

theorem Growth.bound (h : Growth φ r v) (p : 0 ≤ φ) (nn : ∀ i, 0 ≤ v i)
    (pos : 0 ≤ R) (cap : φ + r ≤ 2*R) (k : ℕ) (hk : 5 ≤ k) (c : ℕ) :
    thin φ v k c ≤ R^(k-5) * thin φ v 5 c := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k le ih =>
    rw [thin,show k+1-5=k-5+1 by omega,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    linarith only [h.shift p k le c, mul_le_mul_of_nonneg_right cap (thin_nn p nn k c)]

#print axioms Growth.bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
