import Uniform2754LateWeightedCash

namespace Uniform2754.EndColumn

theorem complement (b m n : ℕ) (hb : 0 < b) (hm : m ≤ n) :
    ((b:ℚ)^(n-m)) / (b:ℚ)^n = 1 / (b:ℚ)^m := by
  rw [div_eq_div_iff (by positivity) (by positivity),←pow_add,Nat.sub_add_cancel hm,one_mul]

theorem scale_term (x : ℚ) (q c d n : ℕ) (hc : c ≤ 2) (hd : d ≤ n) :
    x * q / 1024^c * (1/2048)^d * d.factorial =
      x / (1024^2 * 2048^n) * (↑(q * 1024^(2-c) * 2048^(n-d) * d.factorial) : ℚ) := by
  have a := complement 1024 c 2 (by decide) hc
  have b := complement 2048 d n (by decide) hd
  push_cast at a b ⊢
  rw [div_pow,one_pow,← b,div_eq_mul_one_div (x * q),← a]
  ring

#print axioms scale_term
end Uniform2754.EndColumn
