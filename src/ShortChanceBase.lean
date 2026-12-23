import ShortChance

/-! UNTESTED. Boundary values of `shortChance`: with no attempts left (n = 0) or with all 26 rejections used
(j ≥ 26) its value is at least 1, so the bound is trivial there. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. At the boundary the value is at least 1. -/
theorem one_le_shortChance {n j : ℕ} (h : n = 0 ∨ 26 ≤ j) : 1 ≤ shortChance n j := by
  unfold shortChance
  rcases h with rfl | h
  · have : (0 : ℝ) ≤ (1/65536 : ℝ)^(26 - j) := pow_nonneg (by norm_num) _
    rw [pow_zero]
    linarith
  · have : (0 : ℝ) ≤ (1 - 1/121000 : ℝ)^n := pow_nonneg (by norm_num) _
    rw [Nat.sub_eq_zero_of_le h, pow_zero]
    linarith

#print axioms one_le_shortChance
end
end Short2755.Primary.RootGame.RetryBudget
