import ShortChance

/-! UNTESTED. Rational form of the short per-request bound, for rational consumers such as `AllRows.many`: a rational
failure probability dominated (as a real) by `shortChance (2^25) 0` is at most 1/2^395 as a rational. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. Transfer of the real envelope to a rational bound. -/
theorem rat_fail_le {p : ℚ} (h : ((1 - p : ℚ) : ℝ) ≤ shortChance (2^25) 0) : 1 - p ≤ 1/2^395 := by
  have t := h.trans shortChance_25
  have d : (((1 - p : ℚ)) : ℝ) ≤ ((1/2^395 : ℚ) : ℝ) := by
    push_cast at t ⊢
    exact t
  exact_mod_cast d

#print axioms rat_fail_le
end
end Short2755.Primary.RootGame.RetryBudget
