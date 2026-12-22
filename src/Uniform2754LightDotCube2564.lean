import Uniform2754LightDotRowZero2564
import Uniform2754LightDotRowOne2564
import Uniform2754LightDotRowTwo2564
import Uniform2754LightDotRowThree2564
import Uniform2754LightDotRowFour2564
import Uniform2754LightDotRowFive2564
import Uniform2754LightDotRowSix2564
import Uniform2754LightDotRowSeven2564
import Uniform2754LightDotRowEight2564
import Uniform2754LightDotRowNine2564
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixty-four and load twenty-five from the ten dot rows `dotRow25W64_0` to `dotRow25W64_9`
through `shortDots_cube_ten`, with `q = 25` and the stage two ages `(126, 127)` (sum `253 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube25W64 : cubeGuard smallSetup25W64 2 (smallSetup25W64.state 2) = true := by
  apply shortDots_cube_ten smallSetup25W64 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow25W64_0
  | 1 => exact dotRow25W64_1
  | 2 => exact dotRow25W64_2
  | 3 => exact dotRow25W64_3
  | 4 => exact dotRow25W64_4
  | 5 => exact dotRow25W64_5
  | 6 => exact dotRow25W64_6
  | 7 => exact dotRow25W64_7
  | 8 => exact dotRow25W64_8
  | 9 => exact dotRow25W64_9
  | _+10 => omega

#print axioms secondCube25W64
end WarmCore.Intake.Light.Stream
