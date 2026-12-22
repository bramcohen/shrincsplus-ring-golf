import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 6, column 6 of the third load 20 cube, the cells `g < 9` with `6 + 6 + g <= 20`. -/
theorem thirdLayerSixCol6_20 : ∀ g, g < 9 → thirdCell20 6 6 g = true :=
  thirdCell20_of_split 6 6 9 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSixCol6_20
end WarmCore.Intake.Light.Stream
