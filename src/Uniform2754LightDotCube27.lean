import Uniform2754LightDotRowZero27
import Uniform2754LightDotRowOne27
import Uniform2754LightDotRowTwo27
import Uniform2754LightDotRowThree27
import Uniform2754LightDotRowFour27
import Uniform2754LightDotRowFive27
import Uniform2754LightDotRowSix27
import Uniform2754LightDotRowSeven27
import Uniform2754LightDotRowEight27
import Uniform2754LightDotRowNine27
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixteen and load twenty-seven from the ten dot rows `dotRow27_0` to `dotRow27_9`
through `shortDots_cube_ten`, with `q = 27` and the stage two ages `(30, 31)` (sum `61 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube27 : cubeGuard smallSetup27 2 (smallSetup27.state 2) = true := by
  apply shortDots_cube_ten smallSetup27 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow27_0
  | 1 => exact dotRow27_1
  | 2 => exact dotRow27_2
  | 3 => exact dotRow27_3
  | 4 => exact dotRow27_4
  | 5 => exact dotRow27_5
  | 6 => exact dotRow27_6
  | 7 => exact dotRow27_7
  | 8 => exact dotRow27_8
  | 9 => exact dotRow27_9
  | _+10 => omega

#print axioms secondCube27
end WarmCore.Intake.Light.Stream
