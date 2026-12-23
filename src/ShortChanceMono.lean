import ShortChance

/-! UNTESTED. `shortChance n j` grows with the rejection count j (through the truncated 26 - j) and shrinks as the
attempt count n grows. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. Monotone in the rejection count. -/
theorem shortChance_mono_j (n : ℕ) {j j' : ℕ} (h : j ≤ j') : shortChance n j ≤ shortChance n j' := by
  unfold shortChance
  have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1/65536 by norm_num) (show (1/65536 : ℝ) ≤ 1 by norm_num)
    (show 26 - j' ≤ 26 - j by omega)
  linarith

/-- UNTESTED. Antitone in the attempt count. -/
theorem shortChance_anti_n (j : ℕ) {n n' : ℕ} (h : n ≤ n') : shortChance n' j ≤ shortChance n j := by
  unfold shortChance
  have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 - 1/121000 by norm_num)
    (show (1 - 1/121000 : ℝ) ≤ 1 by norm_num) h
  linarith

#print axioms shortChance_mono_j
#print axioms shortChance_anti_n
end
end Short2755.Primary.RootGame.RetryBudget
