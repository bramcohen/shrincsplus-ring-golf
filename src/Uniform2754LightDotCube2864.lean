import Uniform2854LightDotRowZero2864
import Uniform2854LightDotRowOne2864
import Uniform2854LightDotRowTwo2864
import Uniform2854LightDotRowThree2864
import Uniform2854LightDotRowFour2864
import Uniform2854LightDotRowFive2864
import Uniform2854LightDotRowSix2864
import Uniform2854LightDotRowSeven2864
import Uniform2854LightDotRowEight2864
import Uniform2854LightDotRowNine2864
import Uniform2854LightShortDotTen

/-! UNTESTED. The second cube guard at width sixty-four and load twenty-eight from the ten dot rows `dotRow28W64_0` to `dotRow28W64_9`
through `shortDots_cube_ten`, with `q = 28` and the stage two ages `(128, 128)` (sum `283 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube28W64 : cubeGuard smallSetup28W64 2 (smallSetup28W64.state 2) = true := by
  apply shortDots_cube_ten smallSetup28W64 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow28W64_0
  | 1 => exact dotRow28W64_1
  | 2 => exact dotRow28W64_2
  | 3 => exact dotRow28W64_3
  | 4 => exact dotRow28W64_4
  | 5 => exact dotRow28W64_5
  | 6 => exact dotRow28W64_6
  | 7 => exact dotRow28W64_7
  | 8 => exact dotRow28W64_8
  | 9 => exact dotRow28W64_9
  | _+10 => omega

#print axioms secondCube28W64
end WarmCore.Intake.Light.Stream
