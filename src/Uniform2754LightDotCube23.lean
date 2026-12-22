import Uniform2754LightDotRowZero23
import Uniform2754LightDotRowOne23
import Uniform2754LightDotRowTwo23
import Uniform2754LightDotRowThree23
import Uniform2754LightDotRowFour23
import Uniform2754LightDotRowFive23
import Uniform2754LightDotRowSix23
import Uniform2754LightDotRowSeven23
import Uniform2754LightDotRowEight23
import Uniform2754LightDotRowNine23
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixteen and load twenty-three from the ten dot rows `dotRow23_0` to `dotRow23_9`
through `shortDots_cube_ten`, with `q = 23` and the stage two ages `(30, 31)` (sum `61 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube23 : cubeGuard smallSetup23 2 (smallSetup23.state 2) = true := by
  apply shortDots_cube_ten smallSetup23 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow23_0
  | 1 => exact dotRow23_1
  | 2 => exact dotRow23_2
  | 3 => exact dotRow23_3
  | 4 => exact dotRow23_4
  | 5 => exact dotRow23_5
  | 6 => exact dotRow23_6
  | 7 => exact dotRow23_7
  | 8 => exact dotRow23_8
  | 9 => exact dotRow23_9
  | _+10 => omega

#print axioms secondCube23
end WarmCore.Intake.Light.Stream
