import Uniform2754LightShortDot
import Uniform2754LightRootSmall2464

/-! UNTESTED. The dot cell row at index five for the width sixty-four ten-layer setup at load twenty-four: `shortDot smallSetup24W64 5`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube24W64`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow24W64_5 : (List.range 10).all (shortDot smallSetup24W64 5) = true := by
  decide +kernel

#print axioms dotRow24W64_5
end WarmCore.Intake.Light.Stream
