import Uniform2754LightDotRowZero2732
import Uniform2754LightDotRowOne2732
import Uniform2754LightDotRowTwo2732
import Uniform2754LightDotRowThree2732
import Uniform2754LightDotRowFour2732
import Uniform2754LightDotRowFive2732
import Uniform2754LightDotRowSix2732
import Uniform2754LightDotRowSeven2732
import Uniform2754LightDotRowEight2732
import Uniform2754LightDotRowNine2732
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width thirty-two and load twenty-seven from the ten dot rows `dotRow27W32_0` to `dotRow27W32_9`
through `shortDots_cube_ten`, with `q = 27` and the stage two ages `(62, 63)` (sum `127 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube27W32 : cubeGuard smallSetup27W32 2 (smallSetup27W32.state 2) = true := by
  apply shortDots_cube_ten smallSetup27W32 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow27W32_0
  | 1 => exact dotRow27W32_1
  | 2 => exact dotRow27W32_2
  | 3 => exact dotRow27W32_3
  | 4 => exact dotRow27W32_4
  | 5 => exact dotRow27W32_5
  | 6 => exact dotRow27W32_6
  | 7 => exact dotRow27W32_7
  | 8 => exact dotRow27W32_8
  | 9 => exact dotRow27W32_9
  | _+10 => omega

#print axioms secondCube27W32
end WarmCore.Intake.Light.Stream
