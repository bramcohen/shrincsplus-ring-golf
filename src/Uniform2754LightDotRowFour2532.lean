import Uniform2754LightShortDot
import Uniform2754LightRootSmall2532

/-! UNTESTED. The dot cell row at index four for the width thirty-two ten-layer setup at load twenty-five: `shortDot smallSetup25W32 4`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube25W32`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow25W32_4 : (List.range 10).all (shortDot smallSetup25W32 4) = true := by
  decide +kernel

#print axioms dotRow25W32_4
end WarmCore.Intake.Light.Stream
