import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 7, column 8 of the third load 20 cube, the cells `g < 6` with `7 + 8 + g <= 20`. -/
theorem thirdLayerSevenCol8_20 : ∀ g, g < 6 → thirdCell20 7 8 g = true :=
  thirdCell20_of_split 7 8 6 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSevenCol8_20
end WarmCore.Intake.Light.Stream
