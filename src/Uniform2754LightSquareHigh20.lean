import Uniform2754LightSquareRows20

namespace WarmCore.Intake.Light.Stream
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem row20_high (l : Nat) (lo : 5 ≤ l) (hi : l < 10) : row20 l = true := by
  have rest : (List.range 5).all (fun j => row20 (j+5)) = true := by decide +kernel
  have e := List.all_eq_true.mp rest (l-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel lo] at e

theorem slots20 : slotSquare smallSetup20 = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have hi : l < 10 := List.mem_range.mp hl
  by_cases h : l < 5
  · exact row20_low l h
  · exact row20_high l (by omega) hi

theorem smallSetup20_one : smallSetup20.test 1 = true :=
  squareGuard_next smallSetup20 0 (by rw [← slotSquare_eq]; exact slots20)

#print axioms smallSetup20_one
end WarmCore.Intake.Light.Stream
