import Uniform2754LightDotRowZero2432
import Uniform2754LightDotRowOne2432
import Uniform2754LightDotRowTwo2432
import Uniform2754LightDotRowThree2432
import Uniform2754LightDotRowFour2432
import Uniform2754LightDotRowFive2432
import Uniform2754LightDotRowSix2432
import Uniform2754LightDotRowSeven2432
import Uniform2754LightDotRowEight2432
import Uniform2754LightDotRowNine2432
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width thirty-two and load twenty-four from the ten dot rows `dotRow24W32_0` to `dotRow24W32_9`
through `shortDots_cube_ten`, with `q = 24` and the stage two ages `(62, 63)` (sum `125 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube24W32 : cubeGuard smallSetup24W32 2 (smallSetup24W32.state 2) = true := by
  apply shortDots_cube_ten smallSetup24W32 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow24W32_0
  | 1 => exact dotRow24W32_1
  | 2 => exact dotRow24W32_2
  | 3 => exact dotRow24W32_3
  | 4 => exact dotRow24W32_4
  | 5 => exact dotRow24W32_5
  | 6 => exact dotRow24W32_6
  | 7 => exact dotRow24W32_7
  | 8 => exact dotRow24W32_8
  | 9 => exact dotRow24W32_9
  | _+10 => omega

#print axioms secondCube24W32
end WarmCore.Intake.Light.Stream
