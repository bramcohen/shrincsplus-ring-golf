import Uniform2754LightThirdRow64
import Uniform2754LightThirdRow64L1
import Uniform2754LightThirdRow64L2
import Uniform2754LightThirdRow64L3
import Uniform2754LightThirdRow64L4
import Uniform2754LightClippedRows

/-! UNTESTED. Stage three at load 20 width 64: the clipped rows for layers zero through four, the pilot layer zero and the new layers one through four,
the low half of `dotCube_of_rows_split`. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. Layers below five as clipped rows. -/
theorem thirdLow64 : ∀ l, l < 5 → ClippedRow smallSetup64 3 (thirdZero smallSetup64) l := by
  intro l h5
  interval_cases l
  · exact clippedRow_of_full _ _ _ _ (fun i g hi hg => thirdRow64 i hi g hg)
  · exact thirdRow64L1
  · exact thirdRow64L2
  · exact thirdRow64L3
  · exact thirdRow64L4

#print axioms thirdLow64
end WarmCore.Intake.Light.Stream
