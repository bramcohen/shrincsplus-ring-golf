import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 9, column 7 of the third load 20 cube, the cells `g < 5` with `9 + 7 + g <= 20`. -/
theorem thirdLayerNineCol7_20 : ∀ g, g < 5 → thirdCell20 9 7 g = true :=
  thirdCell20_of_split 9 7 5 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerNineCol7_20
end WarmCore.Intake.Light.Stream
