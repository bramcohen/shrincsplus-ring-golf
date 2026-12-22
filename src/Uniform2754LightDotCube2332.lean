import Uniform2754LightDotRowZero2332
import Uniform2754LightDotRowOne2332
import Uniform2754LightDotRowTwo2332
import Uniform2754LightDotRowThree2332
import Uniform2754LightDotRowFour2332
import Uniform2754LightDotRowFive2332
import Uniform2754LightDotRowSix2332
import Uniform2754LightDotRowSeven2332
import Uniform2754LightDotRowEight2332
import Uniform2754LightDotRowNine2332
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width thirty-two and load twenty-three from the ten dot rows `dotRow23W32_0` to `dotRow23W32_9`
through `shortDots_cube_ten`, with `q = 23` and the stage two ages `(62, 63)` (sum `125 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube23W32 : cubeGuard smallSetup23W32 2 (smallSetup23W32.state 2) = true := by
  apply shortDots_cube_ten smallSetup23W32 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow23W32_0
  | 1 => exact dotRow23W32_1
  | 2 => exact dotRow23W32_2
  | 3 => exact dotRow23W32_3
  | 4 => exact dotRow23W32_4
  | 5 => exact dotRow23W32_5
  | 6 => exact dotRow23W32_6
  | 7 => exact dotRow23W32_7
  | 8 => exact dotRow23W32_8
  | 9 => exact dotRow23W32_9
  | _+10 => omega

#print axioms secondCube23W32
end WarmCore.Intake.Light.Stream
