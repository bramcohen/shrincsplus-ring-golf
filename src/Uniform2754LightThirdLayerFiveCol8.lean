import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 5, column 8 of the third load 20 cube, the cells `g < 8` with `5 + 8 + g <= 20`. -/
theorem thirdLayerFiveCol8_20 : ∀ g, g < 8 → thirdCell20 5 8 g = true :=
  thirdCell20_of_split 5 8 8 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerFiveCol8_20
end WarmCore.Intake.Light.Stream
