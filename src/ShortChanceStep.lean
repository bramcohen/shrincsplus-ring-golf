import ShortChance

/-! UNTESTED. One step of `shortChance`: one more attempt multiplies the first term by q = 1-1/121000, and while
fewer than 26 rejections are used the second term is p = 1/65536 times the term with one more rejection. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. Unfolding one attempt for j below 26. -/
theorem shortChance_succ (n j : ℕ) (hj : j < 26) :
    shortChance (n + 1) j = (1 - 1/121000 : ℝ) * (1 - 1/121000 : ℝ)^n +
      (1/65536 : ℝ) * (1/65536 : ℝ)^(26 - (j + 1)) := by
  unfold shortChance
  rw [show 26 - j = (26 - (j + 1)) + 1 by omega, pow_succ, pow_succ]
  ring

/-- UNTESTED. The same value with one rejection fewer: the second term gains a factor p. -/
theorem shortChance_split (n j : ℕ) (hj : j < 26) :
    shortChance n j = (1 - 1/121000 : ℝ)^n + (1/65536 : ℝ) * (1/65536 : ℝ)^(26 - (j + 1)) := by
  unfold shortChance
  rw [show 26 - j = (26 - (j + 1)) + 1 by omega, pow_succ]
  ring

#print axioms shortChance_succ
#print axioms shortChance_split
end
end Short2755.Primary.RootGame.RetryBudget
