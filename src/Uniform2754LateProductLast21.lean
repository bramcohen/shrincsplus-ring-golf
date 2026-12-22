import Uniform2754LateProductLast

namespace Uniform2754.LateProduct
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem last_21_16_0 : terminalCheck 21 16 0 = true := by
  decide +kernel

theorem last_21_16_1 : terminalCheck 21 16 1 = true := by
  decide +kernel

theorem last_21_32_0 : terminalCheck 21 32 0 = true := by
  decide +kernel

theorem last_21_32_1 : terminalCheck 21 32 1 = true := by
  decide +kernel

theorem last_21_64_0 : terminalCheck 21 64 0 = true := by
  decide +kernel

theorem last_21_64_1 : terminalCheck 21 64 1 = true := by
  decide +kernel

theorem last_21 {u c : Nat} (hu : u = 16 ∨ u = 32 ∨ u = 64) (hc : c < 2) :
    terminalCheck 21 u c = true := by
  have : c = 0 ∨ c = 1 := by omega
  rcases hu with rfl | rfl | rfl <;> rcases this with rfl | rfl
  · exact last_21_16_0
  · exact last_21_16_1
  · exact last_21_32_0
  · exact last_21_32_1
  · exact last_21_64_0
  · exact last_21_64_1

#print axioms last_21
end Uniform2754.LateProduct
