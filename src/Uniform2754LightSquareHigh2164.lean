import Uniform2754LightSquare2164

/-! UNTESTED. The remaining slot rows for width 64 at load twenty-one and the first successor test. `row21W64_high`
covers `5 <= l < 10`, `slots21W64` is `slotSquare smallSetup21W64` and `smallSetup21W64_one` is the test at 1. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row21W64_high (l : Nat) (lo : 5 ≤ l) (hi : l < 10) : row21W64 l = true := by
  have rest : (List.range 5).all (fun j => row21W64 (j+5)) = true := by decide +kernel
  have e := List.all_eq_true.mp rest (l-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel lo] at e

theorem slots21W64 : slotSquare smallSetup21W64 = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have hi : l < 10 := List.mem_range.mp hl
  by_cases h : l < 5
  · exact row21W64_low l h
  · exact row21W64_high l (by omega) hi

theorem smallSetup21W64_one : smallSetup21W64.test 1 = true :=
  squareGuard_next smallSetup21W64 0 (by rw [← slotSquare_eq]; exact slots21W64)

#print axioms smallSetup21W64_one
end WarmCore.Intake.Light.Stream
