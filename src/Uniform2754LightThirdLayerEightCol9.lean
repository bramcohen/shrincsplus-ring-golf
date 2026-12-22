import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 8, column 9 of the third load 20 cube, the cells `g < 4` with `8 + 9 + g <= 20`. -/
theorem thirdLayerEightCol9_20 : ∀ g, g < 4 → thirdCell20 8 9 g = true :=
  thirdCell20_of_split 8 9 4 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerEightCol9_20
end WarmCore.Intake.Light.Stream
