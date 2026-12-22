import Uniform2854LightDotRowZero28
import Uniform2854LightDotRowOne28
import Uniform2854LightDotRowTwo28
import Uniform2854LightDotRowThree28
import Uniform2854LightDotRowFour28
import Uniform2854LightDotRowFive28
import Uniform2854LightDotRowSix28
import Uniform2854LightDotRowSeven28
import Uniform2854LightDotRowEight28
import Uniform2854LightDotRowNine28
import Uniform2854LightShortDotTen

/-! UNTESTED. The second cube guard at width sixteen and load twenty-eight from the ten dot rows `dotRow28_0` to `dotRow28_9`
through `shortDots_cube_ten`, with `q = 28` and the stage two ages `(30, 31)` (sum `61 <= 4096`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube28 : cubeGuard smallSetup28 2 (smallSetup28.state 2) = true := by
  apply shortDots_cube_ten smallSetup28 (by decide) (by decide) (by decide +kernel)
  intro l hl
  match l with
  | 0 => exact dotRow28_0
  | 1 => exact dotRow28_1
  | 2 => exact dotRow28_2
  | 3 => exact dotRow28_3
  | 4 => exact dotRow28_4
  | 5 => exact dotRow28_5
  | 6 => exact dotRow28_6
  | 7 => exact dotRow28_7
  | 8 => exact dotRow28_8
  | 9 => exact dotRow28_9
  | _+10 => omega

#print axioms secondCube28
end WarmCore.Intake.Light.Stream
