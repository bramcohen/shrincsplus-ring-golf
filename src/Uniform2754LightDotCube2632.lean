import Uniform2754LightDotRowZero2632
import Uniform2754LightDotRowOne2632
import Uniform2754LightDotRowTwo2632
import Uniform2754LightDotRowThree2632
import Uniform2754LightDotRowFour2632
import Uniform2754LightDotRowFive2632
import Uniform2754LightDotRowSix2632
import Uniform2754LightDotRowSeven2632
import Uniform2754LightDotRowEight2632
import Uniform2754LightDotRowNine2632
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width thirty-two and load twenty-six from the ten dot rows `dotRow26W32_0` to `dotRow26W32_9`
through `shortDots_cube_ten`, with `q = 26` and the stage two ages `(62, 63)` (sum `126 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube26W32 : cubeGuard smallSetup26W32 2 (smallSetup26W32.state 2) = true := by
  apply shortDots_cube_ten smallSetup26W32 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow26W32_0
  | 1 => exact dotRow26W32_1
  | 2 => exact dotRow26W32_2
  | 3 => exact dotRow26W32_3
  | 4 => exact dotRow26W32_4
  | 5 => exact dotRow26W32_5
  | 6 => exact dotRow26W32_6
  | 7 => exact dotRow26W32_7
  | 8 => exact dotRow26W32_8
  | 9 => exact dotRow26W32_9
  | _+10 => omega

#print axioms secondCube26W32
end WarmCore.Intake.Light.Stream
