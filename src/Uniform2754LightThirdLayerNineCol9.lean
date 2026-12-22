import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 9, column 9 of the third load 20 cube, the cells `g < 3` with `9 + 9 + g <= 20`. -/
theorem thirdLayerNineCol9_20 : ∀ g, g < 3 → thirdCell20 9 9 g = true :=
  thirdCell20_of_split 9 9 3 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerNineCol9_20
end WarmCore.Intake.Light.Stream
