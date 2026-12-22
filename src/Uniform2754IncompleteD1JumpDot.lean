import Uniform2754IncompleteD1JumpWord
import Uniform2754IncompleteD1QuietScale

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def jumpDot (d k b x n : ℕ) (f : ℕ → ℚ) :=
  (∑ i ∈ range 29, (jumpCoeff d k b x n i : ℚ) * f i) / 2^quietExponent d

theorem jumpDotZero (d b x n : ℕ) (f : ℕ → ℚ) : jumpDot d 0 b x n f = 0 := by
  cases d <;> simp [jumpDot,jumpCoeff]

theorem jumpDotBase {k : ℕ} (pos : 0 < k) (hk : k ≤ 28) (b x n : ℕ) (f : ℕ → ℚ) :
    jumpDot 0 k b x n f =
      binomial k (fun i => (jumpRate k b x n i : ℚ) / 2^(k+48) * f i) := by
  rw [jumpDot,div_eq_mul_inv,sum_mul,binomial]
  symm
  refine (sum_congr rfl (g:=fun i => (jumpCoeff 0 k b x n i : ℚ) * f i *
    ((2:ℚ)^quietExponent 0)⁻¹) ?_).trans (sum_subset (range_mono (by omega)) ?_)
  · intro i _
    rw [jumpCoeff,if_neg pos.ne',mul_right_comm _ (f i),←div_eq_mul_inv,
      show quietExponent 0 = 48+28 by decide,quietScale _ _ _ hk,Nat.cast_mul,Nat.add_comm 48 k,
      mul_div_assoc,mul_assoc]
  intro i _ ne
  have lt : k < i := by have := mt mem_range.mpr ne; omega
  simp [jumpCoeff,Nat.choose_eq_zero_of_lt lt]

theorem jumpDotNext {k : ℕ} (pos : 0 < k) (hk : k ≤ 28) (d b x n : ℕ) (f : ℕ → ℚ) :
    jumpDot (d+1) k b x n f =
      binomial k (fun i => jumpDot d i (quietBit (3-(d+1)) k b i)
        (extendCode x n b (k-i)) (nextLen n b (k-i)) f) / 2^k := by
  unfold jumpDot binomial
  rw [div_eq_mul_inv,sum_mul]
  simp only [jumpCoeff,if_neg pos.ne',fastBinomialEq]
  have scale (v : ℕ) (a : ℚ) :
      (↑(v * 2^(28-k)) : ℚ) * a * ((2:ℚ)^quietExponent (d+1))⁻¹ =
        (v : ℚ) * a / 2^quietExponent d / 2^k := by
    rw [mul_right_comm _ a,←div_eq_mul_inv,quietExponentSucc,quietScale _ _ _ hk,
      div_mul_eq_mul_div,pow_add,div_div]
  simp only [scale]
  simp only [div_eq_mul_inv,Nat.cast_sum,Nat.cast_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [mul_assoc]

#print axioms jumpDotBase
#print axioms jumpDotNext
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
