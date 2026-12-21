import Uniform2754SmallWide
import Uniform2754ChainMomentEnvelope

/-! Evaluate the integer rates in an envelope by reading one limb
of a product. The coefficient bound holds through load 73. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Envelope
open Polynomial _root_.Uniform2754.Small.Packed
noncomputable section
set_option maxHeartbeats 2400000

def digits : ℕ → (ℕ → ℕ) → ℕ[X]
  | 0, _ => 1
  | n+1, f => (1 + C (f 0) * X) * digits n (fun i => f (i+1))

def rateWord : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 1
  | n+1, f => (1 + f 0 * 2^240) * rateWord n (fun i => f (i+1))

theorem eval_digits (n : ℕ) (f : ℕ → ℕ) :
    (digits n f).eval (2^240) = rateWord n f := by
  induction n generalizing f with
  | zero => simp [digits,rateWord]
  | succ n ih => simp only [digits,rateWord,eval_mul,eval_add,eval_one,eval_C,eval_X,ih]

theorem digits_cap (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 8) :
    (digits n f).eval 1 ≤ 9^n := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,pow_succ']
    simp only [eval_mul,eval_add,eval_one,eval_C,eval_X,mul_one]
    exact Nat.mul_le_mul (by have := hf 0; omega) (ih _ (fun i => hf (i+1)))

theorem digits_coeff (n : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    (((digits n f).coeff d * d.factorial : ℕ) : ℚ) =
      coeff n (fun i => (f i : ℚ)) d := by
  induction n generalizing f d with
  | zero => cases d <;> simp [digits,coeff,Polynomial.coeff_one]
  | succ n ih =>
    cases d with
    | zero =>
      rw [digits,add_mul,one_mul,mul_assoc,Polynomial.coeff_add,coeff_C_mul,
        coeff_X_mul_zero,mul_zero,add_zero,ih,coeff]
      cases n <;> rfl
    | succ d =>
      rw [digits,add_mul,one_mul,mul_assoc,Polynomial.coeff_add,coeff_C_mul,
        coeff_X_mul,coeff,← ih (fun i => f (i+1)) (d+1),← ih (fun i => f (i+1)) d]
      rw [Nat.factorial_succ]
      push_cast
      ring

def fastCoeff (n : ℕ) (f : ℕ → ℕ) (d : ℕ) :=
  limb (2^240) (rateWord n f) d * d.factorial

theorem fastCoeff_eq {n : ℕ} (hn : n ≤ 73) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 8) (d : ℕ) :
    (fastCoeff n f d : ℚ) = coeff n (fun i => (f i : ℚ)) d := by
  have fit : (digits n f).eval 1 < 2^240 :=
    (digits_cap n f hf).trans_lt
      ((Nat.pow_le_pow_right (by decide : 0 < 9) hn).trans_lt (by decide +kernel))
  rw [fastCoeff,← eval_digits,polynomial_limb _ _ fit,digits_coeff]

#print axioms fastCoeff_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Envelope
