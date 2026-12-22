import Uniform2754LightDotRowZero25
import Uniform2754LightDotRowOne25
import Uniform2754LightDotRowTwo25
import Uniform2754LightDotRowThree25
import Uniform2754LightDotRowFour25
import Uniform2754LightDotRowFive25
import Uniform2754LightDotRowSix25
import Uniform2754LightDotRowSeven25
import Uniform2754LightDotRowEight25
import Uniform2754LightDotRowNine25
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixteen and load twenty-five from the ten dot rows `dotRow25_0` to `dotRow25_9`
through `shortDots_cube_ten`, with `q = 25` and the stage two ages `(30, 31)` (sum `61 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube25 : cubeGuard smallSetup25 2 (smallSetup25.state 2) = true := by
  apply shortDots_cube_ten smallSetup25 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow25_0
  | 1 => exact dotRow25_1
  | 2 => exact dotRow25_2
  | 3 => exact dotRow25_3
  | 4 => exact dotRow25_4
  | 5 => exact dotRow25_5
  | 6 => exact dotRow25_6
  | 7 => exact dotRow25_7
  | 8 => exact dotRow25_8
  | 9 => exact dotRow25_9
  | _+10 => omega

#print axioms secondCube25
end WarmCore.Intake.Light.Stream
