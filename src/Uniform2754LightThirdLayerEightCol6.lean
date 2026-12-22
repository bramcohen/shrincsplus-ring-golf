import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 8, column 6 of the third load 20 cube, the cells `g < 7` with `8 + 6 + g <= 20`. -/
theorem thirdLayerEightCol6_20 : ∀ g, g < 7 → thirdCell20 8 6 g = true :=
  thirdCell20_of_split 8 6 7 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerEightCol6_20
end WarmCore.Intake.Light.Stream
