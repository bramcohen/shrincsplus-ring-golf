import ShortChance

/-! UNTESTED. The public skip constant `RetryBudget.R = 1 - 1/120000` is below 1 - 1/121000, so its 2^25-th power is
at most `(1 - 1/121000)^(2^25)`, which the splitting `2^25 = 1024 * 128 * 256` of `ShortChance` bounds by
1/2^396; over the rationals this gives `R^(2^25) ≤ 1/2^396`, hence ≤ 1/2^395. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section
set_option exponentiation.threshold 1024

/-- UNTESTED. The first term of `shortChance (2^25) 0` alone is at most 1/2^396. -/
theorem shortFirst_396 : (1 - 1/121000 : ℝ)^(2^25) ≤ 1/2^396 := by
  have h := pow_le_pow_left₀
    (pow_nonneg (pow_nonneg (show (0 : ℝ) ≤ 1 - 1/121000 by norm_num) 1024) 128)
    shortBlock131072 256
  have c : ((175/512 : ℝ))^256 ≤ 1/2^396 := by norm_num
  rw [show (2^25 : ℕ) = 1024 * 128 * 256 by norm_num, pow_mul, pow_mul]
  exact h.trans c

/-- UNTESTED. `R^(2^25) ≤ 1/2^396` over ℚ. -/
theorem R_pow_396 : R^(2^25) ≤ 1/2^396 := by
  have hR : (R : ℝ) = 1 - 1/120000 := by
    unfold R
    push_cast
    ring
  have h0 : (0 : ℝ) ≤ R := by rw [hR]; norm_num
  have h1 : (R : ℝ) ≤ 1 - 1/121000 := by rw [hR]; norm_num
  have a := (pow_le_pow_left₀ h0 h1 (2^25)).trans shortFirst_396
  have d : (((R^(2^25) : ℚ)) : ℝ) ≤ ((1/2^396 : ℚ) : ℝ) := by
    push_cast
    exact a
  exact_mod_cast d

/-- UNTESTED. `R^(2^25) ≤ 1/2^395` over ℚ. -/
theorem R_pow_short : R^(2^25) ≤ 1/2^395 := R_pow_396.trans (by norm_num)

#print axioms shortFirst_396
#print axioms R_pow_396
#print axioms R_pow_short
end
end Short2755.Primary.RootGame.RetryBudget
