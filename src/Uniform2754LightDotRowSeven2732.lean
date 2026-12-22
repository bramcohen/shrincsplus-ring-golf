import Uniform2754LightShortDot
import Uniform2754LightRootSmall2732

/-! UNTESTED. The dot cell row at index seven for the width thirty-two ten-layer setup at load twenty-seven: `shortDot smallSetup27W32 7`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube27W32`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow27W32_7 : (List.range 10).all (shortDot smallSetup27W32 7) = true := by
  decide +kernel

#print axioms dotRow27W32_7
end WarmCore.Intake.Light.Stream
