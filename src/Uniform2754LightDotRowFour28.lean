import Uniform2854LightShortDot
import Uniform2854LightRootSmall28

/-! UNTESTED. The dot cell row at index four for the width sixteen ten-layer setup at load twenty-eight: `shortDot smallSetup28 4`
for the ten cells `i = 0 .. 9`, one of the ten rows of `secondCube28`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow28_4 : (List.range 10).all (shortDot smallSetup28 4) = true := by
  decide +kernel

#print axioms dotRow28_4
end WarmCore.Intake.Light.Stream
