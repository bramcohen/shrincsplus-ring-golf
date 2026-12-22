import Uniform2754LightRootSmall2232
import Uniform2754LightSquareZero

/-! UNTESTED. The width 32 load 22 first successor through the `G = 0` cells only, as `ZeroRun22`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareZero_smallSetup22W32 : squareZero smallSetup22W32 = true := by
  decide +kernel

theorem smallSetup22W32_one : smallSetup22W32.test 1 = true :=
  squareZero_test smallSetup22W32 squareZero_smallSetup22W32

#print axioms smallSetup22W32_one
end WarmCore.Intake.Light.Stream
