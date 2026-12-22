import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 6, column 8 of the third load 20 cube, the cells `g < 7` with `6 + 8 + g <= 20`. -/
theorem thirdLayerSixCol8_20 : ∀ g, g < 7 → thirdCell20 6 8 g = true :=
  thirdCell20_of_split 6 8 7 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSixCol8_20
end WarmCore.Intake.Light.Stream
