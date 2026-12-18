import Uniform2754RimArithmeticScale
import Uniform2754RimArithmeticEnd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

theorem transfer_small_le (c h : ℕ) (small : c+h ≤ 1) :
    transfer c h ≤ limit sparseReceipt c h := by
  apply le_trans _ (endpoint_le c h (by omega))
  have p : (c = 0 ∧ h = 0) ∨ (c = 0 ∧ h = 1) ∨ (c = 1 ∧ h = 0) := by omega
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [transfer_small.1]
    decide +kernel
  · rw [transfer_small.2.1]
    decide +kernel
  · rw [transfer_small.2.2]
    decide +kernel

#print axioms transfer_small_le
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
