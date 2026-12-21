import Uniform2754IncompleteD1FifthNumbers

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem fifthScale (v i : ℕ) (hi : i ≤ 28) :
    (↑(v * 2^(28-i+96)) : ℚ) / 2^202 = (v : ℚ) / 2^(78+i) := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_div_iff (by positivity) (by positivity),
    mul_assoc,←pow_add,show 28-i+96+(78+i) = 202 by omega]

theorem fifthMix (i : ℕ) (hi : i ≤ 28) (f : ℕ → ℚ) (a : ℚ)
    (eq : ∀ j ≤ i, f j = if i = 0 then 0 else (fifthFinal i j : ℚ) / 2^78 * a / 2^i) :
    binomial i f = (fifthStay i : ℚ) / 2^202 * a := by
  rw [binomial,fifthStay]
  by_cases zero : i = 0
  · rw [if_pos zero,Nat.cast_zero,zero_div,zero_mul]
    apply sum_eq_zero
    intro j hj
    rw [eq j (Nat.le_of_lt_succ (mem_range.mp hj)),if_pos zero,mul_zero]
  rw [if_neg zero,fifthScale _ _ hi,fastBinomialEq,Nat.cast_sum,sum_div,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [eq j (Nat.le_of_lt_succ (mem_range.mp hj)),if_neg zero,Nat.cast_mul,
    mul_div_assoc,pow_add,←div_div]
  ring

theorem fifthPairScale (fee v i : ℕ) (hi : i ≤ 28) (a : ℚ) :
    (fee : ℚ) / 2^(i+96) * ((v : ℚ) / 2^78 * a) =
      (↑(fee * v * 2^(28-i)) : ℚ) / 2^202 * a := by
  rw [←mul_assoc,div_mul_div_comm,←pow_add]
  apply congrArg (· * a)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    div_eq_div_iff (by positivity) (by positivity),mul_assoc _ ((2:ℚ)^(28-i)),
    ←pow_add,show 28-i+(i+96+78) = 202 by omega]

#print axioms fifthMix
#print axioms fifthPairScale
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
