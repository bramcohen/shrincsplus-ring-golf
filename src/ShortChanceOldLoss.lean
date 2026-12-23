import ShortChanceRPow

/-! UNTESTED. The old envelope already reaches 1/2^389 at the shorter fuel 2^25: `loss (2^25) 26 = R^(2^25) + D^26`
with `R^(2^25) ≤ 1/2^396` and `D^26 = 1/2^390`. No stronger rate assumption is used. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section
set_option exponentiation.threshold 1024

/-- UNTESTED. Old envelope at fuel 2^25. -/
theorem loss_25 : loss (2^25) 26 ≤ 1/2^389 := by
  have r := R_pow_396
  have d : D^26 = 1/2^390 := by
    unfold D
    norm_num
  unfold loss
  rw [d]
  calc R^(2^25) + 1/2^390 ≤ 1/2^396 + 1/2^390 := by linarith
    _ ≤ 1/2^389 := by norm_num

#print axioms loss_25
end
end Short2755.Primary.RootGame.RetryBudget
