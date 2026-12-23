import ShortChance

/-! UNTESTED. The public skip constant `RetryBudget.R = 1 - 1/120000` is below 1 - 1/121000, so its 2^25-th power is
at most the first term of `shortChance (2^25) 0`, hence at most 1/2^395, over the rationals. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. `R^(2^25) ≤ 1/2^395` over ℚ. -/
theorem R_pow_short : R^(2^25) ≤ 1/2^395 := by
  have hR : (R : ℝ) = 1 - 1/120000 := by
    unfold R
    push_cast
    ring
  have h0 : (0 : ℝ) ≤ R := by rw [hR]; norm_num
  have h1 : (R : ℝ) ≤ 1 - 1/121000 := by rw [hR]; norm_num
  have a := pow_le_pow_left₀ h0 h1 (2^25)
  have b : (0 : ℝ) ≤ (1/65536 : ℝ)^(26 - 0) := pow_nonneg (by norm_num) _
  have c := shortChance_25
  unfold shortChance at c
  have d : (((R^(2^25) : ℚ)) : ℝ) ≤ ((1/2^395 : ℚ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast d

#print axioms R_pow_short
end
end Short2755.Primary.RootGame.RetryBudget
