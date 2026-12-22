import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 8, column 8 of the third load 20 cube, the cells `g < 5` with `8 + 8 + g <= 20`. -/
theorem thirdLayerEightCol8_20 : ∀ g, g < 5 → thirdCell20 8 8 g = true :=
  thirdCell20_of_split 8 8 5 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerEightCol8_20
end WarmCore.Intake.Light.Stream
