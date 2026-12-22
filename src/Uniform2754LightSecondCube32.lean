import Uniform2754LightSecondZero32
import Uniform2754LightSecondOne32
import Uniform2754LightSecondTwo32
import Uniform2754LightSecondThree32
import Uniform2754LightSecondFour32
import Uniform2754LightSecondFive32
import Uniform2754LightSecondSix32
import Uniform2754LightSecondSeven32
import Uniform2754LightSecondEight32
import Uniform2754LightSecondNine32

/-! UNTESTED. The second cube guard at width 32 and load twenty: every short cell row `0` to `9` of `smallSetup32` passes
(`shortRow32_0` to `shortRow32_9`), so `shortCells_cube` gives `cubeGuard smallSetup32 2 (smallSetup32.state 2)`, as
`SecondCube20`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube32 : cubeGuard smallSetup32 2 (smallSetup32.state 2) = true := by
  apply shortCells_cube
  apply List.all_eq_true.mpr
  intro l hl
  have lt : l < 10 := List.mem_range.mp hl
  match l with
  | 0 => exact shortRow32_0
  | 1 => exact shortRow32_1
  | 2 => exact shortRow32_2
  | 3 => exact shortRow32_3
  | 4 => exact shortRow32_4
  | 5 => exact shortRow32_5
  | 6 => exact shortRow32_6
  | 7 => exact shortRow32_7
  | 8 => exact shortRow32_8
  | 9 => exact shortRow32_9
  | _+10 => omega

#print axioms secondCube32
end WarmCore.Intake.Light.Stream
