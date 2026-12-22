import Uniform2754LightRootSmall25
import Uniform2754LightSquareZero

/-! UNTESTED. The width 16 load 25 first successor through the `G = 0` cells only, as `ZeroRun22`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareZero_smallSetup25 : squareZero smallSetup25 = true := by
  decide +kernel

theorem smallSetup25_one : smallSetup25.test 1 = true :=
  squareZero_test smallSetup25 squareZero_smallSetup25

#print axioms smallSetup25_one
end WarmCore.Intake.Light.Stream
