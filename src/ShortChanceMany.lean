import ShortChance

/-! UNTESTED. Batch form of the short per-request bound: if each of at most 2^41 requests succeeds with probability
p where 1 - p ≤ 1/2^395, all succeed with probability at least 1 - 1/2^354 (Bernoulli). This states only the
arithmetic; it makes no claim about which fuel a given play uses. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section
set_option exponentiation.threshold 1024

/-- UNTESTED. Bernoulli bound for at most 2^41 requests. -/
theorem manyShort (p : ℚ) (n : ℕ) (hp : 0 ≤ p) (h : 1 - p ≤ 1/2^395) (hn : n ≤ 2^41) :
    1 - 1/2^354 ≤ p^n := by
  have b := one_add_mul_le_pow (show -2 ≤ p - 1 by linarith only [hp]) n
  rw [show 1 + (p - 1) = p by ring] at b
  have t : (n : ℚ) ≤ 2^41 := by exact_mod_cast hn
  have c := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) n)
  have d : (n : ℚ) * (1/2^395) ≤ 1/2^354 := by
    have := mul_le_mul_of_nonneg_right t (show (0 : ℚ) ≤ 1/2^395 by norm_num)
    exact this.trans (by norm_num)
  linarith only [c, b, d]

#print axioms manyShort
end
end Short2755.Primary.RootGame.RetryBudget
