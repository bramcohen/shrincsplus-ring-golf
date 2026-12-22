import Uniform2754LightSquare64Q20

/-! UNTESTED. The remaining slot rows for width sixty-four at load twenty and the first successor test. `row64_high`
covers `5 <= l < 10`, `slots64` is `slotSquare smallSetup64` and `smallSetup64_one` is `smallSetup64.test 1`, as the
width thirty-two statements. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row64_high (l : Nat) (lo : 5 ≤ l) (hi : l < 10) : row64 l = true := by
  have rest : (List.range 5).all (fun j => row64 (j+5)) = true := by decide +kernel
  have e := List.all_eq_true.mp rest (l-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel lo] at e

theorem slots64 : slotSquare smallSetup64 = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have hi : l < 10 := List.mem_range.mp hl
  by_cases h : l < 5
  · exact row64_low l h
  · exact row64_high l (by omega) hi

theorem smallSetup64_one : smallSetup64.test 1 = true :=
  squareGuard_next smallSetup64 0 (by rw [← slotSquare_eq]; exact slots64)

#print axioms smallSetup64_one
end WarmCore.Intake.Light.Stream
