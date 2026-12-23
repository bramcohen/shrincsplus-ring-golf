import ShortChanceEnd
import ShortChanceCoeff

/-! UNTESTED. The short envelope at the public skip constant: a table with skip weight at most `RetryBudget.R`,
retry weight at most `(1/120000)/65536`, boundary values at most 1 and the skip/retry recurrence is at most 1/2^395
after 2^25 or more attempts with no rejection used. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. `table_end` with the coefficient premises from `shortChance_coeff`. -/
theorem table_end_R (F : ℕ → ℕ → ℝ) {S r : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ (R : ℝ)) (hr0 : 0 ≤ r)
    (hr : r ≤ (1/120000 : ℝ) / 65536) (terminal : ∀ n j, (n = 0 ∨ 26 ≤ j) → F n j ≤ 1)
    (recurrence : ∀ n j, j < 26 → F (n + 1) j ≤ S * F n j + r * F n (j + 1)) {n : ℕ} (hn : 2 ^ 25 ≤ n) :
    F n 0 ≤ 1/2^395 :=
  table_end F hS0 hr0 (shortChance_coeff hS hr).1 (shortChance_coeff hS hr).2 terminal recurrence hn

#print axioms table_end_R
end
end Short2755.Primary.RootGame.RetryBudget
