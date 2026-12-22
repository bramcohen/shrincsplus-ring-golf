import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 9, column 6 of the third load 20 cube, the cells `g < 6` with `9 + 6 + g <= 20`. -/
theorem thirdLayerNineCol6_20 : ∀ g, g < 6 → thirdCell20 9 6 g = true :=
  thirdCell20_of_split 9 6 6 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerNineCol6_20
end WarmCore.Intake.Light.Stream
