import Uniform2754LightThirdRow32
import Uniform2754LightThirdRow32L1
import Uniform2754LightThirdRow32L2
import Uniform2754LightThirdRow32L3
import Uniform2754LightThirdRow32L4
import Uniform2754LightClippedRows

/-! UNTESTED. Stage three at load 20 width 32: the clipped rows for layers zero through four, the pilot layer zero and the new layers one through four,
the low half of `dotCube_of_rows_split`. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. Layers below five as clipped rows. -/
theorem thirdLow32 : ∀ l, l < 5 → ClippedRow smallSetup32 3 (thirdZero smallSetup32) l := by
  intro l h5
  interval_cases l
  · exact clippedRow_of_full _ _ _ _ (fun i g hi hg => thirdRow32 i hi g hg)
  · exact thirdRow32L1
  · exact thirdRow32L2
  · exact thirdRow32L3
  · exact thirdRow32L4

#print axioms thirdLow32
end WarmCore.Intake.Light.Stream
