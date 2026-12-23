import ShortChanceMix

/-! UNTESTED. The two premises of `shortChance_mix` follow from a skip weight at most `R = 1 - 1/120000` and a retry
weight at most `(1/120000)/65536`; the second premise holds with equality at the extreme weights. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. Coefficient premises of the one-step bound from the skip and retry weights. -/
theorem shortChance_coeff {S r : ℝ} (hS : S ≤ (R : ℝ)) (hr : r ≤ (1/120000 : ℝ) / 65536) :
    S + r ≤ 1 - 1/121000 ∧ S * (1/65536) + r ≤ 1/65536 := by
  have hR : (R : ℝ) = 1 - 1/120000 := by
    unfold R
    push_cast
    ring
  rw [hR] at hS
  have m := mul_le_mul_of_nonneg_right hS (show (0 : ℝ) ≤ 1/65536 by norm_num)
  constructor
  · linarith
  · linarith

/-- UNTESTED. The one-step bound for such weights. -/
theorem shortChance_mix_R {S r : ℝ} (n j : ℕ) (hj : j < 26) (hS : S ≤ (R : ℝ))
    (hr : r ≤ (1/120000 : ℝ) / 65536) :
    S * shortChance n j + r * shortChance n (j + 1) ≤ shortChance (n + 1) j :=
  shortChance_mix n j hj (shortChance_coeff hS hr).1 (shortChance_coeff hS hr).2

#print axioms shortChance_coeff
#print axioms shortChance_mix_R
end
end Short2755.Primary.RootGame.RetryBudget
