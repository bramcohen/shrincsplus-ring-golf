import Uniform2754LightRootSmall23
import Uniform2754LightSquareZero

/-! UNTESTED. The width 16 load 23 first successor through the `G = 0` cells only, as `ZeroRun22`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareZero_smallSetup23 : squareZero smallSetup23 = true := by
  decide +kernel

theorem smallSetup23_one : smallSetup23.test 1 = true :=
  squareZero_test smallSetup23 squareZero_smallSetup23

#print axioms smallSetup23_one
end WarmCore.Intake.Light.Stream
