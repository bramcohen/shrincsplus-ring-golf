import ShortChanceStep

/-! UNTESTED. Generic one-step mixing bound: if an attempt is skipped with weight S and retried with weight r, where
S + r ≤ q and S p + r ≤ p, then S times the value now plus r times the value after one more rejection is at most
the value with one more attempt. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. One-step bound for j below 26. -/
theorem shortChance_mix {S r : ℝ} (n j : ℕ) (hj : j < 26) (h1 : S + r ≤ 1 - 1/121000)
    (h2 : S * (1/65536) + r ≤ 1/65536) :
    S * shortChance n j + r * shortChance n (j + 1) ≤ shortChance (n + 1) j := by
  have e1 : shortChance n (j + 1) = (1 - 1/121000 : ℝ)^n + (1/65536 : ℝ)^(26 - (j + 1)) := rfl
  rw [shortChance_split n j hj, e1, shortChance_succ n j hj]
  have ha : (0 : ℝ) ≤ (1 - 1/121000 : ℝ)^n := pow_nonneg (by norm_num) n
  have hb : (0 : ℝ) ≤ (1/65536 : ℝ)^(26 - (j + 1)) := pow_nonneg (by norm_num) _
  nlinarith [mul_nonneg (sub_nonneg.2 h1) ha, mul_nonneg (sub_nonneg.2 h2) hb]

#print axioms shortChance_mix
end
end Short2755.Primary.RootGame.RetryBudget
