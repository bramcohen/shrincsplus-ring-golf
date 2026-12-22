import Uniform2754LightSquare16Q20
import Uniform2754LightSquareZero

/-! UNTESTED. The width sixteen load twenty first successor through the `G = 0` cells only: `squareZero smallSetup20` by kernel
evaluation, then `squareZero_test`. It is an alternative route to `smallSetup20_one` that evaluates fewer cells. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareZero_small20 : squareZero smallSetup20 = true := by
  decide +kernel

theorem smallSetup20_one_zero : smallSetup20.test 1 = true :=
  squareZero_test smallSetup20 squareZero_small20

#print axioms smallSetup20_one_zero
end WarmCore.Intake.Light.Stream
