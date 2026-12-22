import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 4, column 8 of the third load 20 cube, the cells `g < 9` with `4 + 8 + g <= 20`. -/
theorem thirdLayerFourCol8_20 : ∀ g, g < 9 → thirdCell20 4 8 g = true :=
  thirdCell20_of_split 4 8 9 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerFourCol8_20
end WarmCore.Intake.Light.Stream
