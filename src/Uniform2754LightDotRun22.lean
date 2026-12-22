import Uniform2754LightRootSmall22
import Uniform2754LightAgeBoundOf

/-! UNTESTED. The width sixteen load twenty-two first successor from the dot cells alone: `squareDot smallSetup22` by kernel
evaluation, and `squareDot_test_of` with the generic age bound (`s.q = 22 <= 28`, stage one ages `(15, 16)`). Compare with
`ZeroRun22`, which also evaluates the age cells. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareDot_small22 : squareDot smallSetup22 = true := by
  decide +kernel

theorem smallSetup22_one_dot : smallSetup22.test 1 = true :=
  squareDot_test_of smallSetup22 (by decide +kernel) (by decide +kernel) squareDot_small22

#print axioms smallSetup22_one_dot
end WarmCore.Intake.Light.Stream
