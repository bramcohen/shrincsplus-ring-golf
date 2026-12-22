import Uniform2754LightRootSmall27
import Uniform2754LightSquareZero

/-! UNTESTED. The width 16 load 27 first successor through the `G = 0` cells only, as `ZeroRun22`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareZero_smallSetup27 : squareZero smallSetup27 = true := by
  decide +kernel

theorem smallSetup27_one : smallSetup27.test 1 = true :=
  squareZero_test smallSetup27 squareZero_smallSetup27

#print axioms smallSetup27_one
end WarmCore.Intake.Light.Stream
