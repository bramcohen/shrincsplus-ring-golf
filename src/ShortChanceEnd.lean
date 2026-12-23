import ShortChanceInduct
import ShortChanceMono

/-! UNTESTED. With at least 2^25 attempts and no rejection used, `shortChance` and every table bounded by it through
`le_shortChance` are at most 1/2^395. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. Uniform bound for every fuel of at least 2^25. -/
theorem shortChance_end {n : ℕ} (hn : 2 ^ 25 ≤ n) : shortChance n 0 ≤ 1/2^395 :=
  (shortChance_anti_n 0 hn).trans shortChance_25

/-- UNTESTED. The same bound for a table satisfying the hypotheses of `le_shortChance`. -/
theorem table_end (F : ℕ → ℕ → ℝ) {S r : ℝ} (hS : 0 ≤ S) (hr : 0 ≤ r)
    (h1 : S + r ≤ 1 - 1/121000) (h2 : S * (1/65536) + r ≤ 1/65536)
    (terminal : ∀ n j, (n = 0 ∨ 26 ≤ j) → F n j ≤ 1)
    (recurrence : ∀ n j, j < 26 → F (n + 1) j ≤ S * F n j + r * F n (j + 1)) {n : ℕ} (hn : 2 ^ 25 ≤ n) :
    F n 0 ≤ 1/2^395 :=
  (le_shortChance F hS hr h1 h2 terminal recurrence n 0).trans (shortChance_end hn)

#print axioms shortChance_end
#print axioms table_end
end
end Short2755.Primary.RootGame.RetryBudget
