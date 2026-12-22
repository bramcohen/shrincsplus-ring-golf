import Uniform2854LightDotRowZero2832
import Uniform2854LightDotRowOne2832
import Uniform2854LightDotRowTwo2832
import Uniform2854LightDotRowThree2832
import Uniform2854LightDotRowFour2832
import Uniform2854LightDotRowFive2832
import Uniform2854LightDotRowSix2832
import Uniform2854LightDotRowSeven2832
import Uniform2854LightDotRowEight2832
import Uniform2854LightDotRowNine2832
import Uniform2854LightShortDotTen

/-! UNTESTED. The second cube guard at width thirty-two and load twenty-eight from the ten dot rows `dotRow28W32_0` to `dotRow28W32_9`
through `shortDots_cube_ten`, with `q = 28` and the stage two ages `(62, 63)` (sum `128 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube28W32 : cubeGuard smallSetup28W32 2 (smallSetup28W32.state 2) = true := by
  apply shortDots_cube_ten smallSetup28W32 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow28W32_0
  | 1 => exact dotRow28W32_1
  | 2 => exact dotRow28W32_2
  | 3 => exact dotRow28W32_3
  | 4 => exact dotRow28W32_4
  | 5 => exact dotRow28W32_5
  | 6 => exact dotRow28W32_6
  | 7 => exact dotRow28W32_7
  | 8 => exact dotRow28W32_8
  | 9 => exact dotRow28W32_9
  | _+10 => omega

#print axioms secondCube28W32
end WarmCore.Intake.Light.Stream
