import Uniform2754LightDotRowZero2364
import Uniform2754LightDotRowOne2364
import Uniform2754LightDotRowTwo2364
import Uniform2754LightDotRowThree2364
import Uniform2754LightDotRowFour2364
import Uniform2754LightDotRowFive2364
import Uniform2754LightDotRowSix2364
import Uniform2754LightDotRowSeven2364
import Uniform2754LightDotRowEight2364
import Uniform2754LightDotRowNine2364
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixty-four and load twenty-three from the ten dot rows `dotRow23W64_0` to `dotRow23W64_9`
through `shortDots_cube_ten`, with `q = 23` and the stage two ages `(126, 127)` (sum `253 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube23W64 : cubeGuard smallSetup23W64 2 (smallSetup23W64.state 2) = true := by
  apply shortDots_cube_ten smallSetup23W64 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow23W64_0
  | 1 => exact dotRow23W64_1
  | 2 => exact dotRow23W64_2
  | 3 => exact dotRow23W64_3
  | 4 => exact dotRow23W64_4
  | 5 => exact dotRow23W64_5
  | 6 => exact dotRow23W64_6
  | 7 => exact dotRow23W64_7
  | 8 => exact dotRow23W64_8
  | 9 => exact dotRow23W64_9
  | _+10 => omega

#print axioms secondCube23W64
end WarmCore.Intake.Light.Stream
