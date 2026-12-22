import Uniform2854LightShortDot
import Uniform2854LightRootSmall2864

/-! UNTESTED. The dot cell row at index three for the width sixty-four ten-layer setup at load twenty-eight: `shortDot smallSetup28W64 3`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube28W64`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow28W64_3 : (List.range 10).all (shortDot smallSetup28W64 3) = true := by
  decide +kernel

#print axioms dotRow28W64_3
end WarmCore.Intake.Light.Stream
