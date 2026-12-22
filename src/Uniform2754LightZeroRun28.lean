import Uniform2754LightRootSmall28
import Uniform2754LightSquareZero

/-! UNTESTED. The width 16 load 28 first successor through the `G = 0` cells only, as `ZeroRun22`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareZero_smallSetup28 : squareZero smallSetup28 = true := by
  decide +kernel

theorem smallSetup28_one : smallSetup28.test 1 = true :=
  squareZero_test smallSetup28 squareZero_smallSetup28

#print axioms smallSetup28_one
end WarmCore.Intake.Light.Stream
