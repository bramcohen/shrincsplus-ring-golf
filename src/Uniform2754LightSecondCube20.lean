import Uniform2754LightSecondOne20
import Uniform2754LightSecondTwo20
import Uniform2754LightSecondThree20
import Uniform2754LightSecondFour20
import Uniform2754LightSecondFive20
import Uniform2754LightSecondSix20
import Uniform2754LightSecondSeven20
import Uniform2754LightSecondEight20
import Uniform2754LightSecondNine20

namespace WarmCore.Intake.Light.Stream

theorem secondCube20 : cubeGuard smallSetup20 2 (smallSetup20.state 2) = true := by
  apply shortCells_cube
  apply List.all_eq_true.mpr
  intro l hl
  have lt : l < 10 := List.mem_range.mp hl
  match l with
  | 0 =>
    apply List.all_eq_true.mpr
    intro i hi
    exact shortCell_of_guard _ _ _ (second20_zero i (List.mem_range.mp hi))
  | 1 =>
    apply List.all_eq_true.mpr
    intro i hi
    exact shortCell_of_guard _ _ _ (List.all_eq_true.mp second20_one i hi)
  | 2 => exact shortRow20_2
  | 3 => exact shortRow20_3
  | 4 => exact shortRow20_4
  | 5 => exact shortRow20_5
  | 6 => exact shortRow20_6
  | 7 => exact shortRow20_7
  | 8 => exact shortRow20_8
  | 9 => exact shortRow20_9
  | _+10 => omega

#print axioms secondCube20
end WarmCore.Intake.Light.Stream
