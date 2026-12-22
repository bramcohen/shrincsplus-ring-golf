import Uniform2754LightShortCube
import Uniform2754LightSquare16Q21

/-! UNTESTED. The short cell row at index 8 for the width sixteen ten-layer setup at load twenty-one, as `SecondTwo21`.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem shortRow21_8 : (List.range 10).all (shortCell smallSetup21 8) = true := by
  decide +kernel

#print axioms shortRow21_8
end WarmCore.Intake.Light.Stream
