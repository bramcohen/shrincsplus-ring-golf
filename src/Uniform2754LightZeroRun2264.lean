import Uniform2754LightRootSmall2264
import Uniform2754LightSquareZero

/-! UNTESTED. The width 64 load 22 first successor through the `G = 0` cells only, as `ZeroRun22`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareZero_smallSetup22W64 : squareZero smallSetup22W64 = true := by
  decide +kernel

theorem smallSetup22W64_one : smallSetup22W64.test 1 = true :=
  squareZero_test smallSetup22W64 squareZero_smallSetup22W64

#print axioms smallSetup22W64_one
end WarmCore.Intake.Light.Stream
