import ShortChanceRPow

/-! UNTESTED. The envelope with the sharper rate gap of `RetryRatesGap` (1/49152 instead of D = 1/32768):
`loss49 n k = R^n + (1/49152)^k` is at most 1/2^395 at fuel 2^25 with 26 rejections, since both terms are at most
1/2^396. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section
set_option exponentiation.threshold 1024

/-- UNTESTED. Envelope with rate gap 1/49152. -/
def loss49 (n k : ℕ) : ℚ := R^n + (1/49152 : ℚ)^k

/-- UNTESTED. Short bound for the sharper envelope. -/
theorem loss49_25 : loss49 (2^25) 26 ≤ 1/2^395 := by
  have r := R_pow_396
  have d : (1/49152 : ℚ)^26 ≤ 1/2^396 := by norm_num
  unfold loss49
  calc R^(2^25) + (1/49152 : ℚ)^26 ≤ 1/2^396 + 1/2^396 := add_le_add r d
    _ = 1/2^395 := by norm_num

#print axioms loss49_25
end
end Short2755.Primary.RootGame.RetryBudget
