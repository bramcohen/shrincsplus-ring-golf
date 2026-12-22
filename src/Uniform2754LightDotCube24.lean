import Uniform2754LightDotRowZero24
import Uniform2754LightDotRowOne24
import Uniform2754LightDotRowTwo24
import Uniform2754LightDotRowThree24
import Uniform2754LightDotRowFour24
import Uniform2754LightDotRowFive24
import Uniform2754LightDotRowSix24
import Uniform2754LightDotRowSeven24
import Uniform2754LightDotRowEight24
import Uniform2754LightDotRowNine24
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixteen and load twenty-four from the ten dot rows `dotRow24_0` to `dotRow24_9`
through `shortDots_cube_ten`, with `q = 24` and the stage two ages `(30, 31)` (sum `61 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube24 : cubeGuard smallSetup24 2 (smallSetup24.state 2) = true := by
  apply shortDots_cube_ten smallSetup24 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow24_0
  | 1 => exact dotRow24_1
  | 2 => exact dotRow24_2
  | 3 => exact dotRow24_3
  | 4 => exact dotRow24_4
  | 5 => exact dotRow24_5
  | 6 => exact dotRow24_6
  | 7 => exact dotRow24_7
  | 8 => exact dotRow24_8
  | 9 => exact dotRow24_9
  | _+10 => omega

#print axioms secondCube24
end WarmCore.Intake.Light.Stream
