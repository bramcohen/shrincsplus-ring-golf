import Uniform2754LightShortDot
import Uniform2754LightRootSmall23

/-! UNTESTED. The dot cell row at index seven for the width sixteen ten-layer setup at load twenty-three: `shortDot smallSetup23 7`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube23`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow23_7 : (List.range 10).all (shortDot smallSetup23 7) = true := by
  decide +kernel

#print axioms dotRow23_7
end WarmCore.Intake.Light.Stream
