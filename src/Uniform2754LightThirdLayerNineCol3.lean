import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 9, column 3 of the third load 20 cube, the cells `g < 9` with `9 + 3 + g <= 20`. -/
theorem thirdLayerNineCol3_20 : ∀ g, g < 9 → thirdCell20 9 3 g = true :=
  thirdCell20_of_split 9 3 9 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerNineCol3_20
end WarmCore.Intake.Light.Stream
