import Uniform2754LightShortDot
import Uniform2754LightRootSmall28

/-! UNTESTED. The dot cell row at index zero for the width sixteen ten-layer setup at load twenty-eight: `shortDot smallSetup28 0`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube28`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow28_0 : (List.range 10).all (shortDot smallSetup28 0) = true := by
  decide +kernel

#print axioms dotRow28_0
end WarmCore.Intake.Light.Stream
