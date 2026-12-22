import Uniform2754LightShortDot
import Uniform2754LightRootSmall22

/-! UNTESTED. Timing probe for `ShortDot`: the dot cell row at index two for the width sixteen ten-layer setup at load
twenty-two, `shortDot smallSetup22 2` for the ten cells `i = 0 .. 9`, to compare with `shortRow20_2` (which evaluates the
age fold as well). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem dotRow22_2 : (List.range 10).all (shortDot smallSetup22 2) = true := by
  decide +kernel

#print axioms dotRow22_2
end WarmCore.Intake.Light.Stream
