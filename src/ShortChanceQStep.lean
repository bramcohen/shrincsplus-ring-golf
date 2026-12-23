import ShortChanceMix

/-! UNTESTED. `shortChance_mix` at the rational weights of `RetryBudget.step`: skip weight 1 - b and retry weight
b - a, with a ≥ 1/120000 and the stronger rate premise b - a ≤ b/65536 (the old step only needs b - a ≤ b/32768).
With k rejections left the used count is j = 26 - (k+1). -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. One step at rational weights, for j below 26. -/
theorem shortChance_qstep (n j : ℕ) (hj : j < 26) (a b : ℚ) (ha : 1/120000 ≤ a) (hb : b - a ≤ b/65536) :
    ((1 - b : ℚ) : ℝ) * shortChance n j + ((b - a : ℚ) : ℝ) * shortChance n (j + 1) ≤ shortChance (n + 1) j := by
  have ha' : (1/120000 : ℝ) ≤ (a : ℝ) := by
    have h0 := (Rat.cast_le (K := ℝ)).mpr ha
    push_cast at h0
    exact h0
  have hb' : (b : ℝ) - a ≤ b/65536 := by exact_mod_cast hb
  apply shortChance_mix n j hj
  · push_cast
    linarith
  · push_cast
    linarith

/-- UNTESTED. The same with k rejections left. -/
theorem shortChance_qstep_left (n k : ℕ) (hk : k < 26) (a b : ℚ) (ha : 1/120000 ≤ a) (hb : b - a ≤ b/65536) :
    ((1 - b : ℚ) : ℝ) * shortChance n (26 - (k + 1)) + ((b - a : ℚ) : ℝ) * shortChance n (26 - (k + 1) + 1) ≤
      shortChance (n + 1) (26 - (k + 1)) :=
  shortChance_qstep n (26 - (k + 1)) (by omega) a b ha hb

#print axioms shortChance_qstep
#print axioms shortChance_qstep_left
end
end Short2755.Primary.RootGame.RetryBudget
