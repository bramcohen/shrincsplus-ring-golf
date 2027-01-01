import Uniform2754ChainScalarProof
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

theorem xp : 0 < x := by decide +kernel

def eg (a : ℚ) (n : ℕ) : ℚ := a^n / n.factorial

theorem egNN (j : ℕ) : 0 ≤ eg x j := by
  unfold eg
  exact div_nonneg (pow_nonneg xp.le j) (Nat.cast_nonneg _)

end Uniform2754.ChainScalarProof
