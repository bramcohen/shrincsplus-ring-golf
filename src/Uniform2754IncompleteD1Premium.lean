import Uniform2754IncompleteD1Packed
import Uniform2754IncompleteRowsSound

namespace Uniform2754.D1.Packed
open Finset IncompleteRows
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option Elab.async false

def Covers (M : ℕ → ℚ≥0) (A : ℚ≥0) (q c : ℕ) (x : Prices) :=
  ∀ p : ℕ, 5 ≤ p → p ≤ 9 → ∀ d : ℕ, d+c ≤ q →
    M (d+c) * A ≤ (fee x p : ℚ≥0) * ((p:ℚ≥0)/1000)^d

variable {M : ℕ → ℚ≥0} {A : ℚ≥0} {q c m : ℕ} {x : Prices}

theorem initial (M : ℕ → ℚ≥0) (A : ℚ≥0) (q : ℕ) : Covers M A q (q+1) zero := by
  intro p _ _ d h
  omega

theorem Covers.step (h : Covers M A q (c+1) x) (cap : M c * A ≤ m) :
    Covers M A q c (nextPrices m x) := by
  intro p lo hi d hd
  rw [nextFee,if_pos ⟨lo,hi⟩]
  cases d with
  | zero =>
    rw [zero_add,pow_zero,mul_one]
    exact cap.trans (Nat.cast_le.mpr (Nat.le_max_left _ _))
  | succ d =>
    have small : (fee x p:ℚ≥0) ≤ (bump m (fee x p) p:ℚ≥0) * ((p:ℚ≥0)/1000) := by
      rw [←mul_div_assoc,le_div_iff₀ (by norm_num),mul_comm]
      exact_mod_cast bumpBound m (fee x p) p (by omega)
    rw [show d+1+c = d+(c+1) by omega,pow_succ',←mul_assoc]
    exact (h p lo hi d (by omega)).trans (mul_le_mul_of_nonneg_right small zero_le)

theorem Covers.price (h : Covers M A q c x) (pos : 0 < A)
    {p : ℕ} (lo : 5 ≤ p) (hi : p ≤ 9) :
    premium M q c ((p:ℚ≥0)/1000) * A ≤ (fee x p:ℚ≥0) := by
  rw [←le_div_iff₀ pos]
  apply Finset.sup_le
  intro d hd
  have hp : 0 < (p:ℚ≥0)/1000 := by
    have : 0 < p := by omega
    positivity
  rw [div_le_iff₀ (pow_pos hp d),div_mul_eq_mul_div,le_div_iff₀ pos]
  exact h p lo hi d (by have := mem_range.mp hd; omega)

#print axioms Covers.step
#print axioms Covers.price
end
end Uniform2754.D1.Packed
