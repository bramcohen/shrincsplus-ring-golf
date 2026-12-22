import Uniform2754LightSquare32Q20

/-! UNTESTED. The remaining slot rows for width thirty-two at load twenty and the first successor test. `row32_high`
covers `5 <= l < 10`, `slots32` is `slotSquare smallSetup32` and `smallSetup32_one` is `smallSetup32.test 1`, as the
width sixteen statements. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row32_high (l : Nat) (lo : 5 ≤ l) (hi : l < 10) : row32 l = true := by
  have rest : (List.range 5).all (fun j => row32 (j+5)) = true := by decide +kernel
  have e := List.all_eq_true.mp rest (l-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel lo] at e

theorem slots32 : slotSquare smallSetup32 = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have hi : l < 10 := List.mem_range.mp hl
  by_cases h : l < 5
  · exact row32_low l h
  · exact row32_high l (by omega) hi

theorem smallSetup32_one : smallSetup32.test 1 = true :=
  squareGuard_next smallSetup32 0 (by rw [← slotSquare_eq]; exact slots32)

#print axioms smallSetup32_one
end WarmCore.Intake.Light.Stream
