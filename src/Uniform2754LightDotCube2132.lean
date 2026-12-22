import Uniform2754LightDotRowZero2132
import Uniform2754LightDotRowOne2132
import Uniform2754LightDotRowTwo2132
import Uniform2754LightDotRowThree2132
import Uniform2754LightDotRowFour2132
import Uniform2754LightDotRowFive2132
import Uniform2754LightDotRowSix2132
import Uniform2754LightDotRowSeven2132
import Uniform2754LightDotRowEight2132
import Uniform2754LightDotRowNine2132
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width thirty-two and load twenty-one from the ten dot rows `dotRow21W32_0` to `dotRow21W32_9`
through `shortDots_cube_ten`, with `q = 21` and the stage two ages `(62, 63)` (sum `125 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube21W32 : cubeGuard smallSetup21W32 2 (smallSetup21W32.state 2) = true := by
  apply shortDots_cube_ten smallSetup21W32 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow21W32_0
  | 1 => exact dotRow21W32_1
  | 2 => exact dotRow21W32_2
  | 3 => exact dotRow21W32_3
  | 4 => exact dotRow21W32_4
  | 5 => exact dotRow21W32_5
  | 6 => exact dotRow21W32_6
  | 7 => exact dotRow21W32_7
  | 8 => exact dotRow21W32_8
  | 9 => exact dotRow21W32_9
  | _+10 => omega

#print axioms secondCube21W32
end WarmCore.Intake.Light.Stream
