import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary exponential certificates in NonceRisk2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 5000

open Real

theorem tangent (x : ℝ) : exp x * (1-x) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  rwa [show (1-x) = -x+1 by ring]

theorem quadratic {x b : ℝ} (small : x ≤ 1/2) (sq : x^2 ≤ b^2) :
    exp x ≤ 1 + x + 2*b^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
  calc
    _ ≤ 1 := tangent x
    _ ≤ (1+x+2*x^2)*(1-x) := by
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem peelRate {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1/128) :
    (1+1/2^56)*(exp t-1) ≤ (65/64)*t := by
  have h : exp t - 1 ≤ (128/127)*t := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-t by linarith)
    nlinarith [tangent t, mul_nonneg lo (sub_nonneg.mpr hi)]
  linarith

variable {Z : Type} [Fintype Z]

theorem expCount (X : Z → ℝ) (a : ℝ) (k : ℕ) (E : Z → Prop) [DecidablePred E]
    (moment : (∑ z, exp (X z)) ≤ Fintype.card Z * exp a)
    (large : ∀ z, E z → a + k ≤ X z) :
    ((univ.filter E).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^k := by
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr
  apply le_of_mul_le_mul_right _ (exp_pos a)
  refine le_trans ?_ moment
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (s := univ.filter E) (g := fun z => exp (X z)) ?_).trans ?_
  · intro z hz
    calc
      (2:ℝ)^k * exp a ≤ (exp 1)^k * exp a :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.add_one_le_exp 1]) _) (exp_pos _).le
      _ = exp (a + k) := by rw [← exp_nat_mul, mul_one, ← exp_add, add_comm]
      _ ≤ exp (X z) := Real.exp_le_exp.mpr (large z (mem_filter.mp hz).2)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)

theorem momentStep (X Y : Z → ℝ) (b : ℝ)
    (small : ∀ z, Y z - X z ≤ 1/2)
    (sq : ∀ z, (Y z - X z)^2 ≤ b^2)
    (center : (∑ z, exp (X z) * (Y z - X z)) = 0) :
    (∑ z, exp (Y z)) ≤ (∑ z, exp (X z)) * exp (2*b^2) := by
  have pw (z) : exp (Y z) ≤ exp (X z) * exp (2*b^2) + exp (X z) * (Y z-X z) := by
    have h : exp (Y z-X z) ≤ exp (2*b^2) + (Y z-X z) := by
      linarith [quadratic (small z) (sq z), Real.add_one_le_exp (2*b^2)]
    rw [← mul_add]
    have a := mul_le_mul_of_nonneg_left h (exp_pos (X z)).le
    rw [← exp_add, show X z + (Y z-X z) = Y z by ring] at a
    exact a
  have a := sum_le_sum (s := univ) (fun z _ => pw z)
  rwa [sum_add_distrib, center, add_zero, ← sum_mul] at a

#print axioms tangent
#print axioms quadratic
#print axioms peelRate
#print axioms expCount
#print axioms momentStep
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
