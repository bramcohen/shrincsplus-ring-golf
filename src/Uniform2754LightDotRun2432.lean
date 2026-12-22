import Uniform2754LightRootSmall2432
import Uniform2754LightAgeBoundOf

/-! UNTESTED. The width thirty-two load twenty-four first successor from the dot cells alone, as `DotRun22`:
`squareDot smallSetup24W32` by kernel evaluation, and `squareDot_test_of` with the generic age bound (`s.q = 24 <= 28`,
stage one ages `(31, 32)` summing to `63`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem squareDot_small24W32 : squareDot smallSetup24W32 = true := by
  decide +kernel

theorem smallSetup24W32_one_dot : smallSetup24W32.test 1 = true :=
  squareDot_test_of smallSetup24W32 (by decide +kernel) (by decide +kernel) squareDot_small24W32

#print axioms smallSetup24W32_one_dot
end WarmCore.Intake.Light.Stream
