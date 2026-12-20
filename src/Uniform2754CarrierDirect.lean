import Uniform2754CarrierDerivative
import Uniform2754IncompleteKronecker
import Mathlib.Algebra.Polynomial.Coeff

/-! The reversed factorial layout also absorbs the direct-return rate.
At index H-y the encoded unit is y! times 256^(H-y). -/
namespace Uniform2754.CarrierDerivative
open Polynomial IncompleteKronecker
noncomputable section

def unitAt (H y : ℕ) : ℚ := (y.factorial : ℚ) * 256^(H-y)

theorem unit_step {H y : ℕ} (h : y < H) :
    unitAt H (y+1) = unitAt H y * (1/256) * (y+1 : ℚ) := by
  unfold unitAt
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    show H-y = H-(y+1)+1 by omega,pow_succ]
  ring

theorem outside {p : ℕ → ℚ} {H : ℕ} (hp : ∀ y, H < y → p y = 0)
    (n y : ℕ) (hy : H < y) : direct (1/256) n p y = 0 := by
  induction n generalizing y with
  | zero => rw [direct_zero,hp y hy]
  | succ n ih => rw [direct_step,ih y hy,ih (y+1) (by omega),mul_zero,add_zero]

theorem direct_coeff {H : ℕ} {p : ℕ → ℚ} {P : ℕ[X]}
    (hp : ∀ y, H < y → p y = 0)
    (repr : ∀ y, y ≤ H → (P.coeff (H-y) : ℚ) = unitAt H y * p y)
    (n y : ℕ) (hy : y ≤ H) :
    ((P * (X+1)^n).coeff (H-y) : ℚ) = unitAt H y * direct (1/256) n p y := by
  induction n generalizing y with
  | zero => rw [direct_zero,pow_zero,mul_one,repr y hy]
  | succ n ih =>
    rw [pow_succ,← mul_assoc,mul_add,mul_one,coeff_add,Nat.cast_add,ih y hy,direct_step]
    by_cases eq : y = H
    · subst y
      rw [outside hp n (H+1) (by omega),Nat.sub_self,coeff_mul_X_zero,Nat.cast_zero]
      ring
    · have h : y < H := by omega
      have prev : ((P * (X+1)^n * X).coeff (H-y) : ℚ) =
          unitAt H (y+1) * direct (1/256) n p (y+1) := by
        rw [show H-y = H-(y+1)+1 by omega,coeff_mul_X,ih (y+1) h]
      rw [prev,unit_step h]
      ring

theorem packed_direct {H B : ℕ} {p : ℕ → ℚ} {P : ℕ[X]}
    (hp : ∀ y, H < y → p y = 0)
    (repr : ∀ y, y ≤ H → (P.coeff (H-y) : ℚ) = unitAt H y * p y)
    (n y : ℕ) (hy : y ≤ H) (cap : P.eval 1 * 2^n < B) :
    (((P.eval B * (B+1)^n) / B^(H-y) % B : ℕ) : ℚ) =
      unitAt H y * direct (1/256) n p y := by
  have small : (P * (X+1)^n).eval 1 < B := by
    simpa only [eval_mul,eval_pow,eval_add,eval_X,eval_one,show (1:ℕ)+1=2 from rfl] using cap
  rw [← direct_coeff hp repr n y hy,← kron_decode _ _ small]
  simp only [eval_mul,eval_pow,eval_add,eval_X,eval_one]

#print axioms packed_direct
end
end Uniform2754.CarrierDerivative
