import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 6, column 9 of the third load 20 cube, the cells `g < 6` with `6 + 9 + g <= 20`. -/
theorem thirdLayerSixCol9_20 : ∀ g, g < 6 → thirdCell20 6 9 g = true :=
  thirdCell20_of_split 6 9 6 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSixCol9_20
end WarmCore.Intake.Light.Stream
