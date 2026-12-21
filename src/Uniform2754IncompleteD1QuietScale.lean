import Uniform2754IncompleteD1QuietTail

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem quietScale (v k d : ℕ) (hk : k ≤ 28) :
    (↑(v * 2^(28-k)) : ℚ) / 2^(d+28) = (v : ℚ) / 2^(d+k) := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_div_iff (by positivity) (by positivity),
    mul_assoc,←pow_add,show 28-k+(d+k) = d+28 by omega]

theorem quietMix (k d : ℕ) (hk : k ≤ 28) (f : ℕ → ℚ) (g : ℕ → ℕ) (a : ℚ)
    (eq : ∀ i ≤ k, f i = (g i : ℚ) / 2^quietExponent d * a) :
    binomial k f / 2^k =
      (↑(fastBinomial k g * 2^(28-k)) : ℚ) / 2^quietExponent (d+1) * a := by
  have h : binomial k f = (fastBinomial k g : ℚ) / 2^quietExponent d * a := by
    rw [binomial,fastBinomialEq,Nat.cast_sum,div_eq_mul_inv,sum_mul,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [eq i (Nat.le_of_lt_succ (mem_range.mp hi)),Nat.cast_mul,div_eq_mul_inv]
    simp only [mul_assoc]
  rw [h,quietExponentSucc,quietScale _ _ _ hk,div_mul_eq_mul_div,div_div,←pow_add,
    div_mul_eq_mul_div]

#print axioms quietScale
#print axioms quietMix
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
