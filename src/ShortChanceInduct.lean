import ShortChanceMix
import ShortChanceBase

/-! UNTESTED. Any real failure table bounded by 1 at the boundary (no attempts left, or all 26 rejections used) and
satisfying the skip/retry recurrence with nonnegative weights that meet the `shortChance_mix` premises is bounded
by `shortChance` everywhere. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. Induction on the attempt count. -/
theorem le_shortChance (F : ℕ → ℕ → ℝ) {S r : ℝ} (hS : 0 ≤ S) (hr : 0 ≤ r)
    (h1 : S + r ≤ 1 - 1/121000) (h2 : S * (1/65536) + r ≤ 1/65536)
    (terminal : ∀ n j, (n = 0 ∨ 26 ≤ j) → F n j ≤ 1)
    (recurrence : ∀ n j, j < 26 → F (n + 1) j ≤ S * F n j + r * F n (j + 1)) (n j : ℕ) :
    F n j ≤ shortChance n j := by
  induction n generalizing j with
  | zero => exact (terminal 0 j (Or.inl rfl)).trans (one_le_shortChance (Or.inl rfl))
  | succ n ih =>
    by_cases hj : j < 26
    · exact (recurrence n j hj).trans ((add_le_add (mul_le_mul_of_nonneg_left (ih j) hS)
        (mul_le_mul_of_nonneg_left (ih (j + 1)) hr)).trans (shortChance_mix n j hj h1 h2))
    · exact (terminal (n + 1) j (Or.inr (by omega))).trans (one_le_shortChance (Or.inr (by omega)))

#print axioms le_shortChance
end
end Short2755.Primary.RootGame.RetryBudget
