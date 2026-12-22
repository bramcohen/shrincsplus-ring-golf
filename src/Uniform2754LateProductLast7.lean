import Uniform2754LateProductLast

namespace Uniform2754.LateProduct
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem last_7_16_0 : terminalCheck 7 16 0 = true := by
  decide +kernel

theorem last_7_16_1 : terminalCheck 7 16 1 = true := by
  decide +kernel

theorem last_7_32_0 : terminalCheck 7 32 0 = true := by
  decide +kernel

theorem last_7_32_1 : terminalCheck 7 32 1 = true := by
  decide +kernel

theorem last_7_64_0 : terminalCheck 7 64 0 = true := by
  decide +kernel

theorem last_7_64_1 : terminalCheck 7 64 1 = true := by
  decide +kernel

theorem last_7 {u c : Nat} (hu : u = 16 ∨ u = 32 ∨ u = 64) (hc : c < 2) :
    terminalCheck 7 u c = true := by
  have : c = 0 ∨ c = 1 := by omega
  rcases hu with rfl | rfl | rfl <;> rcases this with rfl | rfl
  · exact last_7_16_0
  · exact last_7_16_1
  · exact last_7_32_0
  · exact last_7_32_1
  · exact last_7_64_0
  · exact last_7_64_1

#print axioms last_7
end Uniform2754.LateProduct
