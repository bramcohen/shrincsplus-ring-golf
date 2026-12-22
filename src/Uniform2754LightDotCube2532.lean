import Uniform2754LightDotRowZero2532
import Uniform2754LightDotRowOne2532
import Uniform2754LightDotRowTwo2532
import Uniform2754LightDotRowThree2532
import Uniform2754LightDotRowFour2532
import Uniform2754LightDotRowFive2532
import Uniform2754LightDotRowSix2532
import Uniform2754LightDotRowSeven2532
import Uniform2754LightDotRowEight2532
import Uniform2754LightDotRowNine2532
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width thirty-two and load twenty-five from the ten dot rows `dotRow25W32_0` to `dotRow25W32_9`
through `shortDots_cube_ten`, with `q = 25` and the stage two ages `(62, 63)` (sum `125 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube25W32 : cubeGuard smallSetup25W32 2 (smallSetup25W32.state 2) = true := by
  apply shortDots_cube_ten smallSetup25W32 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow25W32_0
  | 1 => exact dotRow25W32_1
  | 2 => exact dotRow25W32_2
  | 3 => exact dotRow25W32_3
  | 4 => exact dotRow25W32_4
  | 5 => exact dotRow25W32_5
  | 6 => exact dotRow25W32_6
  | 7 => exact dotRow25W32_7
  | 8 => exact dotRow25W32_8
  | 9 => exact dotRow25W32_9
  | _+10 => omega

#print axioms secondCube25W32
end WarmCore.Intake.Light.Stream
