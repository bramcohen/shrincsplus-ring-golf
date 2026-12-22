import Uniform2754LightShortCube
import Uniform2754LightSquare64Q20

/-! UNTESTED. The short cell row at index two for the width sixty-four ten-layer setup at load twenty, as `SecondTwo32`.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem shortRow64_2 : (List.range 10).all (shortCell smallSetup64 2) = true := by
  decide +kernel

#print axioms shortRow64_2
end WarmCore.Intake.Light.Stream
