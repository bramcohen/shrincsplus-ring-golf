import Uniform2754LightDotRowZero2664
import Uniform2754LightDotRowOne2664
import Uniform2754LightDotRowTwo2664
import Uniform2754LightDotRowThree2664
import Uniform2754LightDotRowFour2664
import Uniform2754LightDotRowFive2664
import Uniform2754LightDotRowSix2664
import Uniform2754LightDotRowSeven2664
import Uniform2754LightDotRowEight2664
import Uniform2754LightDotRowNine2664
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixty-four and load twenty-six from the ten dot rows `dotRow26W64_0` to `dotRow26W64_9`
through `shortDots_cube_ten`, with `q = 26` and the stage two ages `(126, 127)` (sum `263 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube26W64 : cubeGuard smallSetup26W64 2 (smallSetup26W64.state 2) = true := by
  apply shortDots_cube_ten smallSetup26W64 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow26W64_0
  | 1 => exact dotRow26W64_1
  | 2 => exact dotRow26W64_2
  | 3 => exact dotRow26W64_3
  | 4 => exact dotRow26W64_4
  | 5 => exact dotRow26W64_5
  | 6 => exact dotRow26W64_6
  | 7 => exact dotRow26W64_7
  | 8 => exact dotRow26W64_8
  | 9 => exact dotRow26W64_9
  | _+10 => omega

#print axioms secondCube26W64
end WarmCore.Intake.Light.Stream
