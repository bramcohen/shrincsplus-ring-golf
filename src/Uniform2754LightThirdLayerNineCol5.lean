import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 9, column 5 of the third load 20 cube, the cells `g < 7` with `9 + 5 + g <= 20`. -/
theorem thirdLayerNineCol5_20 : ∀ g, g < 7 → thirdCell20 9 5 g = true :=
  thirdCell20_of_split 9 5 7 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerNineCol5_20
end WarmCore.Intake.Light.Stream
