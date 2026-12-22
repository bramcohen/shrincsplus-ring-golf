import Uniform2754LightDotRowZero2232
import Uniform2754LightDotRowOne2232
import Uniform2754LightDotRowTwo2232
import Uniform2754LightDotRowThree2232
import Uniform2754LightDotRowFour2232
import Uniform2754LightDotRowFive2232
import Uniform2754LightDotRowSix2232
import Uniform2754LightDotRowSeven2232
import Uniform2754LightDotRowEight2232
import Uniform2754LightDotRowNine2232
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width thirty-two and load twenty-two from the ten dot rows `dotRow22W32_0` to `dotRow22W32_9`
through `shortDots_cube_ten`, with `q = 22` and the stage two ages `(62, 63)` (sum `125 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube22W32 : cubeGuard smallSetup22W32 2 (smallSetup22W32.state 2) = true := by
  apply shortDots_cube_ten smallSetup22W32 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow22W32_0
  | 1 => exact dotRow22W32_1
  | 2 => exact dotRow22W32_2
  | 3 => exact dotRow22W32_3
  | 4 => exact dotRow22W32_4
  | 5 => exact dotRow22W32_5
  | 6 => exact dotRow22W32_6
  | 7 => exact dotRow22W32_7
  | 8 => exact dotRow22W32_8
  | 9 => exact dotRow22W32_9
  | _+10 => omega

#print axioms secondCube22W32
end WarmCore.Intake.Light.Stream
