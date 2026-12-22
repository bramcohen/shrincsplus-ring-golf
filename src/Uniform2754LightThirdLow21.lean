import Uniform2754LightThirdRow21
import Uniform2754LightThirdRow21L1
import Uniform2754LightThirdRow21L2
import Uniform2754LightThirdRow21L3
import Uniform2754LightThirdRow21L4
import Uniform2754LightClippedRows

/-! UNTESTED. Stage three at load 21 width 16: the clipped rows for layers zero through four, the pilot layer zero and the new layers one through four,
the low half of `dotCube_of_rows_split`. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. Layers below five as clipped rows. -/
theorem thirdLow21 : ∀ l, l < 5 → ClippedRow smallSetup21 3 (thirdZero smallSetup21) l := by
  intro l h5
  interval_cases l
  · exact clippedRow_of_full _ _ _ _ (fun i g hi hg => thirdRow21 i hi g hg)
  · exact thirdRow21L1
  · exact thirdRow21L2
  · exact thirdRow21L3
  · exact thirdRow21L4

#print axioms thirdLow21
end WarmCore.Intake.Light.Stream
