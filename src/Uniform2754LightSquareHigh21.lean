import Uniform2754LightSquare16Q21

/-! UNTESTED. The remaining slot rows for width sixteen at load twenty-one and the first successor test. `row21_high`
covers `5 <= l < 10`, `slots21` is `slotSquare smallSetup21` and `smallSetup21_one` is `smallSetup21.test 1`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row21_high (l : Nat) (lo : 5 ≤ l) (hi : l < 10) : row21 l = true := by
  have rest : (List.range 5).all (fun j => row21 (j+5)) = true := by decide +kernel
  have e := List.all_eq_true.mp rest (l-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel lo] at e

theorem slots21 : slotSquare smallSetup21 = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have hi : l < 10 := List.mem_range.mp hl
  by_cases h : l < 5
  · exact row21_low l h
  · exact row21_high l (by omega) hi

theorem smallSetup21_one : smallSetup21.test 1 = true :=
  squareGuard_next smallSetup21 0 (by rw [← slotSquare_eq]; exact slots21)

#print axioms smallSetup21_one
end WarmCore.Intake.Light.Stream
