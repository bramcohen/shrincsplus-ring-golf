import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 5, column 9 of the third load 20 cube, the cells `g < 7` with `5 + 9 + g <= 20`. -/
theorem thirdLayerFiveCol9_20 : ∀ g, g < 7 → thirdCell20 5 9 g = true :=
  thirdCell20_of_split 5 9 7 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerFiveCol9_20
end WarmCore.Intake.Light.Stream
