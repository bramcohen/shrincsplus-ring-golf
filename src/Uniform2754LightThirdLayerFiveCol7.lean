import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 5, column 7 of the third load 20 cube, the cells `g < 9` with `5 + 7 + g <= 20`. -/
theorem thirdLayerFiveCol7_20 : ∀ g, g < 9 → thirdCell20 5 7 g = true :=
  thirdCell20_of_split 5 7 9 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerFiveCol7_20
end WarmCore.Intake.Light.Stream
