import Uniform2754IncompleteWordZeta
import Uniform2754IncompleteEndFold
namespace Uniform2754.IncompleteEndFold
open Polynomial IncompleteWord IncompleteWordZeta

theorem end_zeta (p : ℕ → ℚ≥0) (fee : ℚ≥0) (L0 L1 : Law)
    (S : ℕ) (hS : S < 16) (k n I : ℕ) :
    zD (fun m i => endDist p fee L0 L1 k n m i 0) S I =
      (C fee * lawPoly (live p 0) S ^ k * lawPoly L0 S ^ n).coeff I *
        (n.factorial : ℚ≥0)⁻¹ := by
  induction n generalizing I with
  | zero =>
    simp only [endDist, if_true, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, inv_one]
    exact start_zeta p fee 0 S hS (by decide) (by simp) k I
  | succ n ih =>
    simp only [endDist, mpush, lt_self_iff_false, if_false, add_zero]
    rw [push_poly _ 0 _ _ S hS (by decide) (by simp) _ _ ih, pow_succ, inv_fact_succ]
    simp only [mul_assoc]

#print axioms end_zeta
end Uniform2754.IncompleteEndFold
