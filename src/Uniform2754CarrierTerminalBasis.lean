import Uniform2754CarrierRestore
import Mathlib.Algebra.Polynomial.Coeff

/-! Repeated convolution with the end counts gives the coefficient
of each power of the truncated shape polynomial. -/
namespace Uniform2754.CarrierTerminal
open Finset Polynomial CarrierDerivative
noncomputable section
set_option maxHeartbeats 1800000

def convolution (ρ : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, h => if h=0 then 1 else 0
  | m+1, h => total (fun j => ρ j * convolution ρ m (h-j)) (h+1)

theorem convolution_eq (ρ : ℕ → ℕ) (H : ℕ) (P : ℕ[X])
    (read : ∀ j ≤ H, P.coeff j = ρ j) (m h : ℕ) (le : h ≤ H) :
    (P^m).coeff h = convolution ρ m h := by
  induction m generalizing h with
  | zero => rw [pow_zero,coeff_one,convolution]
  | succ m ih =>
    rw [pow_succ',coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      convolution,total_eq]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [read j (by omega),ih _ (by omega)]

def power (ρ : ℕ → ℕ) (h m : ℕ) := convolution ρ m h

theorem read_power (ρ : ℕ → ℕ) (P : ℕ → ℕ[X])
    (read : ∀ h j, j ≤ h → (P h).coeff j = ρ j) (h m : ℕ) :
    ((P h)^m).coeff h = power ρ h m := convolution_eq ρ h (P h) (read h) m h le_rfl

#print axioms read_power
end
end Uniform2754.CarrierTerminal
