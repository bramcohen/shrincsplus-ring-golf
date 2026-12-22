import Uniform2754LightDotRowZero22
import Uniform2754LightDotRowOne22
import Uniform2754LightDotRowTwo22
import Uniform2754LightDotRowThree22
import Uniform2754LightDotRowFour22
import Uniform2754LightDotRowFive22
import Uniform2754LightDotRowSix22
import Uniform2754LightDotRowSeven22
import Uniform2754LightDotRowEight22
import Uniform2754LightDotRowNine22
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixteen and load twenty-two from the ten dot rows `dotRow22_0` to `dotRow22_9`
through `shortDots_cube_ten`, with `q = 22` and the stage two ages `(30, 31)` (sum `61 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube22 : cubeGuard smallSetup22 2 (smallSetup22.state 2) = true := by
  apply shortDots_cube_ten smallSetup22 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow22_0
  | 1 => exact dotRow22_1
  | 2 => exact dotRow22_2
  | 3 => exact dotRow22_3
  | 4 => exact dotRow22_4
  | 5 => exact dotRow22_5
  | 6 => exact dotRow22_6
  | 7 => exact dotRow22_7
  | 8 => exact dotRow22_8
  | 9 => exact dotRow22_9
  | _+10 => omega

#print axioms secondCube22
end WarmCore.Intake.Light.Stream
