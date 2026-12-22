import Uniform2754LightThirdLow32
import Uniform2754LightThirdHigh32

/-! UNTESTED. The stage three dot cube at load 20 width 32 from the low and high halves through `dotCube_of_rows_split`. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. The dot cube of stage three on `thirdZero smallSetup32`. -/
theorem thirdDotCube32 : dotCube smallSetup32 3 (thirdZero smallSetup32) = true :=
  dotCube_of_rows_split smallSetup32 3 (thirdZero smallSetup32) 5 thirdLow32 thirdHigh32

#print axioms thirdDotCube32
end WarmCore.Intake.Light.Stream
