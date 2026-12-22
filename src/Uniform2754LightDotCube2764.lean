import Uniform2754LightDotRowZero2764
import Uniform2754LightDotRowOne2764
import Uniform2754LightDotRowTwo2764
import Uniform2754LightDotRowThree2764
import Uniform2754LightDotRowFour2764
import Uniform2754LightDotRowFive2764
import Uniform2754LightDotRowSix2764
import Uniform2754LightDotRowSeven2764
import Uniform2754LightDotRowEight2764
import Uniform2754LightDotRowNine2764
import Uniform2754LightShortDotTen

/-! UNTESTED. The second cube guard at width sixty-four and load twenty-seven from the ten dot rows `dotRow27W64_0` to `dotRow27W64_9`
through `shortDots_cube_ten`, with `q = 27` and the stage two ages `(127, 127)` (sum `273 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube27W64 : cubeGuard smallSetup27W64 2 (smallSetup27W64.state 2) = true := by
  apply shortDots_cube_ten smallSetup27W64 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow27W64_0
  | 1 => exact dotRow27W64_1
  | 2 => exact dotRow27W64_2
  | 3 => exact dotRow27W64_3
  | 4 => exact dotRow27W64_4
  | 5 => exact dotRow27W64_5
  | 6 => exact dotRow27W64_6
  | 7 => exact dotRow27W64_7
  | 8 => exact dotRow27W64_8
  | 9 => exact dotRow27W64_9
  | _+10 => omega

#print axioms secondCube27W64
end WarmCore.Intake.Light.Stream
