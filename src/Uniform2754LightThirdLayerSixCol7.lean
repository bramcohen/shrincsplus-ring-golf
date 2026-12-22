import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 6, column 7 of the third load 20 cube, the cells `g < 8` with `6 + 7 + g <= 20`. -/
theorem thirdLayerSixCol7_20 : ∀ g, g < 8 → thirdCell20 6 7 g = true :=
  thirdCell20_of_split 6 7 8 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSixCol7_20
end WarmCore.Intake.Light.Stream
