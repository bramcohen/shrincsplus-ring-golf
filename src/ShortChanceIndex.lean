import ShortChance

/-! UNTESTED. Translation between rejections left (k, as in `RetryBudget.loss`) and rejections used (j = 26 - k, as
in `shortChance`): at j = 26 - k the second term is p^k, and one more used rejection is one fewer left. The
constants stay those of `shortChance`; no identification with `RetryBudget.D` is made. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. With k rejections left, k at most 26. -/
theorem shortChance_left (n : ℕ) {k : ℕ} (hk : k ≤ 26) :
    shortChance n (26 - k) = (1 - 1/121000 : ℝ)^n + (1/65536 : ℝ)^k := by
  unfold shortChance
  rw [show 26 - (26 - k) = k by omega]

/-- UNTESTED. One more used rejection from 26 - (k+1) is the state with k left. -/
theorem shortChance_left_succ (n : ℕ) {k : ℕ} (hk : k < 26) :
    shortChance n (26 - (k + 1) + 1) = shortChance n (26 - k) := by
  rw [show 26 - (k + 1) + 1 = 26 - k by omega]

#print axioms shortChance_left
#print axioms shortChance_left_succ
end
end Short2755.Primary.RootGame.RetryBudget
