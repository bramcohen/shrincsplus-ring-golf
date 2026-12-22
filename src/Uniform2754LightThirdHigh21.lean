import Uniform2754LightThirdRow21L5
import Uniform2754LightThirdRow21L6
import Uniform2754LightThirdRow21L7
import Uniform2754LightThirdRow21L8
import Uniform2754LightThirdRow21L9

/-! UNTESTED. Stage three at load 21 width 16: the clipped rows for layers five through nine, the upper half. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. Layers five through nine as clipped rows. -/
theorem thirdHigh21 : ∀ l, 5 ≤ l → l < 10 → ClippedRow smallSetup21 3 (thirdZero smallSetup21) l := by
  intro l h5 h10
  interval_cases l
  · exact thirdRow21L5
  · exact thirdRow21L6
  · exact thirdRow21L7
  · exact thirdRow21L8
  · exact thirdRow21L9

#print axioms thirdHigh21
end WarmCore.Intake.Light.Stream
