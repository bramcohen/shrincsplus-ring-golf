import Uniform2754LightSecondZero64
import Uniform2754LightSecondOne64
import Uniform2754LightSecondTwo64
import Uniform2754LightSecondThree64
import Uniform2754LightSecondFour64
import Uniform2754LightSecondFive64
import Uniform2754LightSecondSix64
import Uniform2754LightSecondSeven64
import Uniform2754LightSecondEight64
import Uniform2754LightSecondNine64

/-! UNTESTED. The second cube guard at width 64 and load twenty: every short cell row `0` to `9` of `smallSetup64` passes
(`shortRow64_0` to `shortRow64_9`), so `shortCells_cube` gives `cubeGuard smallSetup64 2 (smallSetup64.state 2)`, as
`SecondCube20`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem secondCube64 : cubeGuard smallSetup64 2 (smallSetup64.state 2) = true := by
  apply shortCells_cube
  apply List.all_eq_true.mpr
  intro l hl
  have lt : l < 10 := List.mem_range.mp hl
  match l with
  | 0 => exact shortRow64_0
  | 1 => exact shortRow64_1
  | 2 => exact shortRow64_2
  | 3 => exact shortRow64_3
  | 4 => exact shortRow64_4
  | 5 => exact shortRow64_5
  | 6 => exact shortRow64_6
  | 7 => exact shortRow64_7
  | 8 => exact shortRow64_8
  | 9 => exact shortRow64_9
  | _+10 => omega

#print axioms secondCube64
end WarmCore.Intake.Light.Stream
