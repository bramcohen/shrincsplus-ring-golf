import Uniform2754ChainRepairGapClipGrow
import Mathlib.Algebra.Polynomial.BigOperators
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2500000

private theorem two_terms {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℕ) :
    x^(r+1) + (r+1 : ℚ)*y*x^r ≤ (x+y)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have g := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [pow_succ (x+y) (r+1)]
    refine le_trans ?_ g
    push_cast
    have e : 0 ≤ (r+1:ℚ)*y^2*x^r := by positivity
    simp only [pow_succ] at *
    linarith only [e]

theorem coeff_prod_bound {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i, 0 ≤ f i) (r : ℕ) :
    (∏ i ∈ s, (1 + C (f i) * Polynomial.X)).coeff r ≤ (∑ i ∈ s, f i)^r / r.factorial := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r <;> simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,add_comm (f i),mul_comm (1+_),mul_add,mul_one,coeff_add,
      ← mul_assoc]
    cases r with
    | zero => simpa using ih 0
    | succ r =>
      rw [coeff_mul_X,coeff_mul_C]
      have h := add_le_add (ih (r+1)) (mul_le_mul_of_nonneg_right (ih r) (hf i))
      refine h.trans ?_
      have e := two_terms (sum_nonneg fun j _ => hf j : 0 ≤ ∑ j ∈ s, f j) (hf i) r
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      have hp : 0 < (r.factorial : ℚ) := by positivity
      field_simp
      linarith

#print axioms coeff_prod_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
