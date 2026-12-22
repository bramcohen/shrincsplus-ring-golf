import Uniform2754LightThirdRow64L5
import Uniform2754LightThirdRow64L6
import Uniform2754LightThirdRow64L7
import Uniform2754LightThirdRow64L8
import Uniform2754LightThirdRow64L9
import Uniform2754LightClippedRows

/-! UNTESTED. Stage three at load 20 width 64: the clipped rows for layers five through nine, the upper half. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. Layers five through nine as clipped rows. -/
theorem thirdHigh64 : ∀ l, 5 ≤ l → l < 10 → ClippedRow smallSetup64 3 (thirdZero smallSetup64) l := by
  intro l h5 h10
  interval_cases l
  · exact thirdRow64L5
  · exact thirdRow64L6
  · exact thirdRow64L7
  · exact thirdRow64L8
  · exact thirdRow64L9

#print axioms thirdHigh64
end WarmCore.Intake.Light.Stream
