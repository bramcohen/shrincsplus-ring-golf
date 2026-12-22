import Uniform2754LightDotRowZero2464
import Uniform2754LightDotRowOne2464
import Uniform2754LightDotRowTwo2464
import Uniform2754LightDotRowThree2464
import Uniform2754LightDotRowFour2464
import Uniform2754LightDotRowFive2464
import Uniform2754LightDotRowSix2464
import Uniform2754LightDotRowSeven2464
import Uniform2754LightDotRowEight2464
import Uniform2754LightDotRowNine2464
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixty-four and load twenty-four from the ten dot rows `dotRow24W64_0` to `dotRow24W64_9`
through `shortDots_cube_ten`, with `q = 24` and the stage two ages `(126, 127)` (sum `253 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube24W64 : cubeGuard smallSetup24W64 2 (smallSetup24W64.state 2) = true := by
  apply shortDots_cube_ten smallSetup24W64 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow24W64_0
  | 1 => exact dotRow24W64_1
  | 2 => exact dotRow24W64_2
  | 3 => exact dotRow24W64_3
  | 4 => exact dotRow24W64_4
  | 5 => exact dotRow24W64_5
  | 6 => exact dotRow24W64_6
  | 7 => exact dotRow24W64_7
  | 8 => exact dotRow24W64_8
  | 9 => exact dotRow24W64_9
  | _+10 => omega

#print axioms secondCube24W64
end WarmCore.Intake.Light.Stream
