import Uniform2754LightRootSmall24
import Uniform2754LightSquareZero

/-! UNTESTED. The width 16 load 24 first successor through the `G = 0` cells only, as `ZeroRun22`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareZero_smallSetup24 : squareZero smallSetup24 = true := by
  decide +kernel

theorem smallSetup24_one : smallSetup24.test 1 = true :=
  squareZero_test smallSetup24 squareZero_smallSetup24

#print axioms smallSetup24_one
end WarmCore.Intake.Light.Stream
