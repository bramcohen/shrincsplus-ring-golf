import Uniform2754LightThirdRow32L5
import Uniform2754LightThirdRow32L6
import Uniform2754LightThirdRow32L7
import Uniform2754LightThirdRow32L8
import Uniform2754LightThirdRow32L9
import Uniform2754LightClippedRows

/-! UNTESTED. Stage three at load 20 width 32: the clipped rows for layers five through nine, the upper half. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. Layers five through nine as clipped rows. -/
theorem thirdHigh32 : ∀ l, 5 ≤ l → l < 10 → ClippedRow smallSetup32 3 (thirdZero smallSetup32) l := by
  intro l h5 h10
  interval_cases l
  · exact thirdRow32L5
  · exact thirdRow32L6
  · exact thirdRow32L7
  · exact thirdRow32L8
  · exact thirdRow32L9

#print axioms thirdHigh32
end WarmCore.Intake.Light.Stream
