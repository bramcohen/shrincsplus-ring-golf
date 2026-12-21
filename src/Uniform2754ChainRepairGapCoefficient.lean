import Uniform2754ChainRepairOuterCoeffs

/-! Integer form of the transposed grouped invoice. The denominator is
shared across all contributing heights, including at degree zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Fold
open Finset

def binomial (n k : ℕ) := n.descFactorial k / k.factorial

theorem binomial_eq (n k : ℕ) : binomial n k = n.choose k := by
  rw [binomial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

def numerator (v : ℕ → ℕ) (t B n r : ℕ) : ℕ :=
  ∑ h ∈ range (n+1), if r ≠ 1 ∧ r ≤ h then
    v h * binomial (n-r) (h-r) * 2^(min 11 (B-t) * (n-h)) else 0

def exponent (t B n r : ℕ) : ℕ :=
  128 + min 11 (B-t) * n + (B-(t+11)) * (r-1)

def weight (v : ℕ → ℕ) (t B n r : ℕ) : ℚ :=
  (numerator v t B n r : ℚ) / 2^(exponent t B n r)

private theorem counts (n h r : ℕ) (hr : r ≤ h) :
    count n h r = h.factorial * (n-r).choose (h-r) := by
  rw [count, Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc,
    Nat.choose_mul_factorial_mul_factorial hr]

private theorem base_eq (t B : ℕ) : base t B = (1:ℚ) / 2^(min 11 (B-t)) := by
  rw [base, div_eq_div_iff (by positivity) (by positivity), ← pow_add,
    show 11-(B-t)+min 11 (B-t)=11 by omega]
  norm_num

private theorem powers (t B n h r : ℕ) (hn : h ≤ n) :
    (2:ℚ)^(exponent t B n r) =
    2^128 * (2^min 11 (B-t))^h * discount B t^(r-1) * 2^(min 11 (B-t)*(n-h)) := by
  rw [exponent, discount, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  rw [add_right_comm _ ((B-(t+11))*(r-1)), add_assoc 128 (min 11 (B-t)*h), ← Nat.left_distrib,
    Nat.add_sub_of_le hn]

private theorem term (a n h r t B : ℕ) (p : ℚ) (hn : h ≤ n) (hr : r ≤ h) :
    Coins.Integers.norm a / h.factorial * (p * base t B ^ h) *
      ((count n h r:ℚ)/discount B t^(r-1)) =
    p * ((a:ℚ) * binomial (n-r) (h-r) * 2^(min 11 (B-t)*(n-h)) /
      2^(exponent t B n r)) := by
  rw [counts _ _ _ hr, Nat.cast_mul, binomial_eq, powers _ _ _ _ _ hn, base_eq,
    div_pow, one_pow, Coins.Integers.norm, Coins.Integers.U, Nat.cast_pow, Nat.cast_ofNat]
  have hd : 0 < discount B t := by unfold discount; positivity
  have hf : 0 < (h.factorial : ℚ) := by positivity
  field_simp

theorem coefficient_eq (v : ℕ → ℕ) (t B m : ℕ) (p : ℚ) (n r : ℕ) :
    Grouped.coefficient (Coins.Integers.census v) t B m p n r =
      price p B m * weight v t B n r := by
  unfold Grouped.coefficient weight numerator
  rw [Nat.cast_sum, sum_div, mul_sum]
  refine sum_congr rfl fun h hh => ?_
  have hn := Nat.lt_succ_iff.mp (mem_range.mp hh)
  by_cases e : r = 0
  · subst r
    simpa [Coins.Integers.census, count] using term (v h) n h 0 t B (price p B m) hn (Nat.zero_le _)
  rw [if_neg e]
  by_cases pos : 2 ≤ r ∧ r ≤ h
  · rw [if_pos pos, if_pos (show r ≠ 1 ∧ r ≤ h by omega), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact term (v h) n h r t B (price p B m) hn pos.2
  · rw [if_neg pos, if_neg (show ¬(r ≠ 1 ∧ r ≤ h) by omega)]
    simp

theorem linear_eq (v : ℕ → ℕ) (t B m : ℕ) (p : ℚ) (n : ℕ) (W : ℕ → ℚ) :
    Grouped.linear (Coins.Integers.census v) t B m p n W =
      price p B m * ∑ r ∈ range (n+1), weight v t B n r * W r := by
  rw [Grouped.transpose, mul_sum]
  simp only [coefficient_eq, mul_assoc]

#print axioms coefficient_eq
#print axioms linear_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Fold
