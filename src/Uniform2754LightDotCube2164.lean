import Uniform2754LightDotRowZero2164
import Uniform2754LightDotRowOne2164
import Uniform2754LightDotRowTwo2164
import Uniform2754LightDotRowThree2164
import Uniform2754LightDotRowFour2164
import Uniform2754LightDotRowFive2164
import Uniform2754LightDotRowSix2164
import Uniform2754LightDotRowSeven2164
import Uniform2754LightDotRowEight2164
import Uniform2754LightDotRowNine2164
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixty-four and load twenty-one from the ten dot rows `dotRow21W64_0` to `dotRow21W64_9`
through `shortDots_cube_ten`, with `q = 21` and the stage two ages `(126, 127)` (sum `253 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube21W64 : cubeGuard smallSetup21W64 2 (smallSetup21W64.state 2) = true := by
  apply shortDots_cube_ten smallSetup21W64 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow21W64_0
  | 1 => exact dotRow21W64_1
  | 2 => exact dotRow21W64_2
  | 3 => exact dotRow21W64_3
  | 4 => exact dotRow21W64_4
  | 5 => exact dotRow21W64_5
  | 6 => exact dotRow21W64_6
  | 7 => exact dotRow21W64_7
  | 8 => exact dotRow21W64_8
  | 9 => exact dotRow21W64_9
  | _+10 => omega

#print axioms secondCube21W64
end WarmCore.Intake.Light.Stream
