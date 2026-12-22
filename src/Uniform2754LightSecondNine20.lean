import Uniform2754LightShortCube
import Uniform2754LightSquare16Q20

/-! UNTESTED. The short cell row at index 9 for the width sixteen ten-layer setup at load twenty, as `SecondTwo20`.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem shortRow20_9 : (List.range 10).all (shortCell smallSetup20 9) = true := by
  decide +kernel

#print axioms shortRow20_9
end WarmCore.Intake.Light.Stream
