import Uniform2754LightSquare2132

/-! UNTESTED. The remaining slot rows for width 32 at load twenty-one and the first successor test. `row21W32_high`
covers `5 <= l < 10`, `slots21W32` is `slotSquare smallSetup21W32` and `smallSetup21W32_one` is the test at 1. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row21W32_high (l : Nat) (lo : 5 ≤ l) (hi : l < 10) : row21W32 l = true := by
  have rest : (List.range 5).all (fun j => row21W32 (j+5)) = true := by decide +kernel
  have e := List.all_eq_true.mp rest (l-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel lo] at e

theorem slots21W32 : slotSquare smallSetup21W32 = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have hi : l < 10 := List.mem_range.mp hl
  by_cases h : l < 5
  · exact row21W32_low l h
  · exact row21W32_high l (by omega) hi

theorem smallSetup21W32_one : smallSetup21W32.test 1 = true :=
  squareGuard_next smallSetup21W32 0 (by rw [← slotSquare_eq]; exact slots21W32)

#print axioms smallSetup21W32_one
end WarmCore.Intake.Light.Stream
