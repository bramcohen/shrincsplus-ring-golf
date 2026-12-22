import Uniform2754LightShortDot
import Uniform2754LightRootSmall2832

/-! UNTESTED. The dot cell row at index seven for the width thirty-two ten-layer setup at load twenty-eight: `shortDot smallSetup28W32 7`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube28W32`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow28W32_7 : (List.range 10).all (shortDot smallSetup28W32 7) = true := by
  decide +kernel

#print axioms dotRow28W32_7
end WarmCore.Intake.Light.Stream
