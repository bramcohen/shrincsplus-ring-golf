import Uniform2754LightSecondOne21
import Uniform2754LightSecondTwo21
import Uniform2754LightSecondThree21
import Uniform2754LightSecondFour21
import Uniform2754LightSecondFive21
import Uniform2754LightSecondSix21
import Uniform2754LightSecondSeven21
import Uniform2754LightSecondEight21
import Uniform2754LightSecondNine21

namespace WarmCore.Intake.Light.Stream

theorem secondCube21 : cubeGuard smallSetup21 2 (smallSetup21.state 2) = true := by
  apply shortCells_cube
  apply List.all_eq_true.mpr
  intro l hl
  have lt : l < 10 := List.mem_range.mp hl
  match l with
  | 0 =>
    apply List.all_eq_true.mpr
    intro i hi
    exact shortCell_of_guard _ _ _ (second21_zero i (List.mem_range.mp hi))
  | 1 =>
    apply List.all_eq_true.mpr
    intro i hi
    exact shortCell_of_guard _ _ _ (List.all_eq_true.mp second21_one i hi)
  | 2 => exact shortRow21_2
  | 3 => exact shortRow21_3
  | 4 => exact shortRow21_4
  | 5 => exact shortRow21_5
  | 6 => exact shortRow21_6
  | 7 => exact shortRow21_7
  | 8 => exact shortRow21_8
  | 9 => exact shortRow21_9
  | _+10 => omega

#print axioms secondCube21
end WarmCore.Intake.Light.Stream
