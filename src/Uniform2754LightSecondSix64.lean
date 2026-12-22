import Uniform2754LightShortCube
import Uniform2754LightSquare64Q20

/-! UNTESTED. The short cell row at index 6 for the width 64 ten-layer setup at load twenty, as `SecondTwo64`.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem shortRow64_6 : (List.range 10).all (shortCell smallSetup64 6) = true := by
  decide +kernel

#print axioms shortRow64_6
end WarmCore.Intake.Light.Stream
