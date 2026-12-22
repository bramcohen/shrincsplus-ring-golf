import Uniform2754LightShortCube
import Uniform2754LightSquare32Q20

/-! UNTESTED. The short cell row at index 6 for the width 32 ten-layer setup at load twenty, as `SecondTwo32`.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem shortRow32_6 : (List.range 10).all (shortCell smallSetup32 6) = true := by
  decide +kernel

#print axioms shortRow32_6
end WarmCore.Intake.Light.Stream
