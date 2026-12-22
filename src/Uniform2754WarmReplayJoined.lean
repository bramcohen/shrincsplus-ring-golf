import Uniform2754WarmReplayJoin500
import Uniform2754WarmReplayJoin501
import Uniform2754WarmReplayJoin502
import Uniform2754WarmReplayJoin503
import Uniform2754WarmReplayJoin511
import Uniform2754WarmReplayJoin512
import Uniform2754WarmReplayJoin513
import Uniform2754WarmReplayJoin523

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
open Adaptive
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

theorem midpoint_verified : needs 28 (Cap.later 28) WarmGrid.midpoint := by
  apply middleReplay
  intro a b hab active c h hc
  have ch : c+h ≤ 28 := by omega
  have lt : c < 29 := by omega
  have cases' : a=0 ∧ b=0 ∨ a=0 ∧ b=1 ∨ a=0 ∧ b=2 ∨ a=0 ∧ b=3 ∨
      a=1 ∧ b=1 ∨ a=1 ∧ b=2 ∨ a=1 ∧ b=3 ∨ a=2 ∧ b=3 := by
    simp only [Cap.Active,Cap.Small] at active
    omega
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact S500.allDigits c h lt ch
  · exact S501.allDigits c h lt ch
  · exact S502.allDigits c h lt ch
  · exact S503.allDigits c h lt ch
  · exact S511.allDigits c h lt ch
  · exact S512.allDigits c h lt ch
  · exact S513.allDigits c h lt ch
  · exact S523.allDigits c h lt ch

#print axioms midpoint_verified
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
