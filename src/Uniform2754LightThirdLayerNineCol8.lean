import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 9, column 8 of the third load 20 cube, the cells `g < 4` with `9 + 8 + g <= 20`. -/
theorem thirdLayerNineCol8_20 : ∀ g, g < 4 → thirdCell20 9 8 g = true :=
  thirdCell20_of_split 9 8 4 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerNineCol8_20
end WarmCore.Intake.Light.Stream
