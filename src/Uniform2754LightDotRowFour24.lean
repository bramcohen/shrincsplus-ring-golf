import Uniform2754LightShortDot
import Uniform2754LightRootSmall24

/-! UNTESTED. The dot cell row at index four for the width sixteen ten-layer setup at load twenty-four: `shortDot smallSetup24 4`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube24`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow24_4 : (List.range 10).all (shortDot smallSetup24 4) = true := by
  decide +kernel

#print axioms dotRow24_4
end WarmCore.Intake.Light.Stream
