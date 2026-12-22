import Uniform2754LightThirdLow64
import Uniform2754LightThirdHigh64

/-! UNTESTED. The stage three dot cube at load 20 width 64 from the low and high halves through `dotCube_of_rows_split`. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. The dot cube of stage three on `thirdZero smallSetup64`. -/
theorem thirdDotCube64 : dotCube smallSetup64 3 (thirdZero smallSetup64) = true :=
  dotCube_of_rows_split smallSetup64 3 (thirdZero smallSetup64) 5 thirdLow64 thirdHigh64

#print axioms thirdDotCube64
end WarmCore.Intake.Light.Stream
