import Uniform2754LightShortDot
import Uniform2754LightRootSmall2364

/-! UNTESTED. The dot cell row at index eight for the width sixty-four ten-layer setup at load twenty-three: `shortDot smallSetup23W64 8`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube23W64`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow23W64_8 : (List.range 10).all (shortDot smallSetup23W64 8) = true := by
  decide +kernel

#print axioms dotRow23W64_8
end WarmCore.Intake.Light.Stream
