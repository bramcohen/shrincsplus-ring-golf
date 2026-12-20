import Uniform2754IncompleteGridCalc
namespace Uniform2754.GridCalc
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 250000
set_option Elab.async false

def Row (r : Nat) : Prop :=
  (∀ i < 10, terminal r 0 i = true) ∧
  (∀ a < 8, terminal r (a+1) 0 = true) ∧
  (∀ d < 4, ∀ j < r, wave r (d+1) (j+1) = true)

theorem row2 : Row 2 := by unfold Row; decide +kernel
theorem row3 : Row 3 := by unfold Row; decide +kernel
theorem row4 : Row 4 := by unfold Row; decide +kernel
theorem row5 : Row 5 := by unfold Row; decide +kernel
theorem row6 : Row 6 := by unfold Row; decide +kernel
theorem row7 : Row 7 := by unfold Row; decide +kernel
theorem row8 : Row 8 := by unfold Row; decide +kernel
theorem row9 : Row 9 := by unfold Row; decide +kernel
theorem row10 : Row 10 := by unfold Row; decide +kernel
theorem row11 : Row 11 := by unfold Row; decide +kernel
theorem row12 : Row 12 := by unfold Row; decide +kernel
theorem row13 : Row 13 := by unfold Row; decide +kernel
theorem row14 : Row 14 := by unfold Row; decide +kernel
theorem row15 : Row 15 := by unfold Row; decide +kernel
theorem row16 : Row 16 := by unfold Row; decide +kernel
theorem row17 : Row 17 := by unfold Row; decide +kernel
theorem row18 : Row 18 := by unfold Row; decide +kernel
theorem row19 : Row 19 := by unfold Row; decide +kernel
theorem row20 : Row 20 := by unfold Row; decide +kernel
theorem row21 : Row 21 := by unfold Row; decide +kernel
theorem row22 : Row 22 := by unfold Row; decide +kernel
theorem row23 : Row 23 := by unfold Row; decide +kernel
theorem row24 : Row 24 := by unfold Row; decide +kernel
theorem row25 : Row 25 := by unfold Row; decide +kernel
theorem row26 : Row 26 := by unfold Row; decide +kernel
theorem row27 : Row 27 := by unfold Row; decide +kernel
theorem row28 : Row 28 := by unfold Row; decide +kernel

#print axioms row28
end Uniform2754.GridCalc
