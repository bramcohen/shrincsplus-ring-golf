import Uniform2754LightDotRowZero2264
import Uniform2754LightDotRowOne2264
import Uniform2754LightDotRowTwo2264
import Uniform2754LightDotRowThree2264
import Uniform2754LightDotRowFour2264
import Uniform2754LightDotRowFive2264
import Uniform2754LightDotRowSix2264
import Uniform2754LightDotRowSeven2264
import Uniform2754LightDotRowEight2264
import Uniform2754LightDotRowNine2264
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixty-four and load twenty-two from the ten dot rows `dotRow22W64_0` to `dotRow22W64_9`
through `shortDots_cube_ten`, with `q = 22` and the stage two ages `(126, 127)` (sum `253 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube22W64 : cubeGuard smallSetup22W64 2 (smallSetup22W64.state 2) = true := by
  apply shortDots_cube_ten smallSetup22W64 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow22W64_0
  | 1 => exact dotRow22W64_1
  | 2 => exact dotRow22W64_2
  | 3 => exact dotRow22W64_3
  | 4 => exact dotRow22W64_4
  | 5 => exact dotRow22W64_5
  | 6 => exact dotRow22W64_6
  | 7 => exact dotRow22W64_7
  | 8 => exact dotRow22W64_8
  | 9 => exact dotRow22W64_9
  | _+10 => omega

#print axioms secondCube22W64
end WarmCore.Intake.Light.Stream
