import Uniform2754LightShortDot
import Uniform2754LightRootSmall2632

/-! UNTESTED. The dot cell row at index eight for the width thirty-two ten-layer setup at load twenty-six: `shortDot smallSetup26W32 8`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube26W32`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow26W32_8 : (List.range 10).all (shortDot smallSetup26W32 8) = true := by
  decide +kernel

#print axioms dotRow26W32_8
end WarmCore.Intake.Light.Stream
