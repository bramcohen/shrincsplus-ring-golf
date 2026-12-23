import ShortChanceMix
import ShortChanceBase

/-! UNTESTED. `le_shortChance` with weights that may depend on the attempt count and the rejections used: pointwise
nonnegative weights meeting the `shortChance_mix` premises at every point suffice. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. Induction on the attempt count with pointwise weights. -/
theorem le_shortChance_var (F S r : ℕ → ℕ → ℝ) (hS : ∀ n j, 0 ≤ S n j) (hr : ∀ n j, 0 ≤ r n j)
    (h1 : ∀ n j, S n j + r n j ≤ 1 - 1/121000) (h2 : ∀ n j, S n j * (1/65536) + r n j ≤ 1/65536)
    (terminal : ∀ n j, (n = 0 ∨ 26 ≤ j) → F n j ≤ 1)
    (recurrence : ∀ n j, j < 26 → F (n + 1) j ≤ S n j * F n j + r n j * F n (j + 1)) (n j : ℕ) :
    F n j ≤ shortChance n j := by
  induction n generalizing j with
  | zero => exact (terminal 0 j (Or.inl rfl)).trans (one_le_shortChance (Or.inl rfl))
  | succ n ih =>
    by_cases hj : j < 26
    · exact (recurrence n j hj).trans ((add_le_add (mul_le_mul_of_nonneg_left (ih j) (hS n j))
        (mul_le_mul_of_nonneg_left (ih (j + 1)) (hr n j))).trans (shortChance_mix n j hj (h1 n j) (h2 n j)))
    · exact (terminal (n + 1) j (Or.inr (by omega))).trans (one_le_shortChance (Or.inr (by omega)))

#print axioms le_shortChance_var
end
end Short2755.Primary.RootGame.RetryBudget
