import Uniform2754LightRootSmall26
import Uniform2754LightSquareZero

/-! UNTESTED. The width 16 load 26 first successor through the `G = 0` cells only, as `ZeroRun22`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareZero_smallSetup26 : squareZero smallSetup26 = true := by
  decide +kernel

theorem smallSetup26_one : smallSetup26.test 1 = true :=
  squareZero_test smallSetup26 squareZero_smallSetup26

#print axioms smallSetup26_one
end WarmCore.Intake.Light.Stream
