import Uniform2753ScreenCensus
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace Uniform2753.CountScreen
namespace Rates
def roundUp (x : ℚ) : ℚ := (⌈x * 2^80⌉ : ℤ) / (2^80 : ℚ)
theorem le_roundUp (x : ℚ) : x ≤ roundUp x := by
 rw [roundUp, le_div_iff₀ (by norm_num : (0 : ℚ) < 2^80)]
 exact Int.le_ceil _
def powUpper (x : ℚ) : ℕ → ℕ → ℚ
 | 0, _ => 1
 | k+1, n => roundUp (x ^ (n % 2) * (powUpper x k (n / 2)) ^ 2)
theorem pow_le_upper (x : ℚ) (hx : 0 ≤ x) (k n : ℕ) (hn : n < 2^k) :
  x ^ n ≤ powUpper x k n := by
 induction k generalizing n with
 | zero =>
   have : n = 0 := by simpa using hn
   simp [this, powUpper]
 | succ k ih =>
   have half : n / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr
    (by rwa [pow_succ] at hn)
   rw [powUpper]
   refine le_trans ?_ (le_roundUp _)
   conv_lhs =>
    rw [← Nat.mod_add_div n 2, pow_add, mul_comm 2, pow_mul]
   exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg hx _) (ih _ half) 2) (pow_nonneg hx _)
def hits : ℕ := 2^24 / 131
def z : ℚ := 1 + 29613885 / 10^13
def bits : ℕ → ℕ | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
def loss : ℕ → ℚ
 | 0 => 39 / 2^36 + 1 / 2^80
 | 1 => 1 / 2^33 + 1 / 2^86
 | 2 => 1 / 2^38 + 1 / 2^86
 | _ => 1 / 2^44 + 1 / 2^86
def chance (n : ℕ) : ℚ := ((hits * n : ℕ) : ℚ) / 2^144
def reject (nx ns : ℕ) : ℚ := ((nx - ns : ℕ) : ℚ) / nx
def denominator (p : ℚ) := 1 - z * (1 - p)
#print axioms pow_le_upper
end Rates
end Uniform2753.CountScreen
