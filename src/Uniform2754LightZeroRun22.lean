import Uniform2754LightRootSmall22
import Uniform2754LightSquareZero

/-! UNTESTED. The width sixteen load twenty-two first successor through the `G = 0` cells only: `squareZero smallSetup22` by kernel
evaluation, then `squareZero_test`, as `ZeroRun20`. With `rootClosed_small22` it gives the root and first successor tests at
load twenty-two. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareZero_small22 : squareZero smallSetup22 = true := by
  decide +kernel

theorem smallSetup22_one : smallSetup22.test 1 = true :=
  squareZero_test smallSetup22 squareZero_small22

#print axioms smallSetup22_one
end WarmCore.Intake.Light.Stream
