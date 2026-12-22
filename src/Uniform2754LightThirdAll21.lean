import Uniform2754LightThirdLow21
import Uniform2754LightThirdHigh21

/-! UNTESTED. The stage three dot cube at load 21 width 16 from the low and high halves through `dotCube_of_rows_split`. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. The dot cube of stage three on `thirdZero smallSetup21`. -/
theorem thirdDotCube21 : dotCube smallSetup21 3 (thirdZero smallSetup21) = true :=
  dotCube_of_rows_split smallSetup21 3 (thirdZero smallSetup21) 5 thirdLow21 thirdHigh21

#print axioms thirdDotCube21
end WarmCore.Intake.Light.Stream
