import ExitCover
namespace Short2755.Primary.Continuation

-- The envelope is for the original raw measure. Removing the entire
-- same-owner slice subtracts its untouched mass before normalization.
def prepay (U : ℕ) : ℕ := 1944 - 1810 / U

theorem discount {U : ℕ} (slot : U = 16 ∨ U = 32)
    {raw first later untouched diffuse : ℚ}
    (cap : raw ≤ 1944/2048)
    (r2 : first ≤ (1/16) / U)
    (future : later ≤ (10*11/2048) / U)
    (union : 1/(U:ℚ) ≤ first + later + untouched)
    (sub : diffuse + untouched ≤ raw) :
    diffuse ≤ (prepay U : ℚ)/2048 := by
  rcases slot with rfl|rfl <;> norm_num [prepay] at * <;> linarith

theorem earlyWeights {U : ℕ} (slot : U = 16 ∨ U = 32) :
    0 < prepay U ∧ prepay U ≤ 2048 ∧
    (1:ℚ)/512 ≤ 32/(8*prepay U) ∧
    (1:ℚ)/1024 ≤ 16/(8*prepay U) ∧
    (1:ℚ)/8192 ≤ 2/(8*prepay U) := by
  rcases slot with rfl|rfl <;> decide +kernel
#print axioms discount
#print axioms earlyWeights
end Short2755.Primary.Continuation
