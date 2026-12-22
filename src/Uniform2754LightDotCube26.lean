import Uniform2754LightDotRowZero26
import Uniform2754LightDotRowOne26
import Uniform2754LightDotRowTwo26
import Uniform2754LightDotRowThree26
import Uniform2754LightDotRowFour26
import Uniform2754LightDotRowFive26
import Uniform2754LightDotRowSix26
import Uniform2754LightDotRowSeven26
import Uniform2754LightDotRowEight26
import Uniform2754LightDotRowNine26
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixteen and load twenty-six from the ten dot rows `dotRow26_0` to `dotRow26_9`
through `shortDots_cube_ten`, with `q = 26` and the stage two ages `(30, 31)` (sum `61 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube26 : cubeGuard smallSetup26 2 (smallSetup26.state 2) = true := by
  apply shortDots_cube_ten smallSetup26 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow26_0
  | 1 => exact dotRow26_1
  | 2 => exact dotRow26_2
  | 3 => exact dotRow26_3
  | 4 => exact dotRow26_4
  | 5 => exact dotRow26_5
  | 6 => exact dotRow26_6
  | 7 => exact dotRow26_7
  | 8 => exact dotRow26_8
  | 9 => exact dotRow26_9
  | _+10 => omega

#print axioms secondCube26
end WarmCore.Intake.Light.Stream
