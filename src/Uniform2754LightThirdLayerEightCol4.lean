import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 8, column 4 of the third load 20 cube, the cells `g < 9` with `8 + 4 + g <= 20`. -/
theorem thirdLayerEightCol4_20 : ∀ g, g < 9 → thirdCell20 8 4 g = true :=
  thirdCell20_of_split 8 4 9 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerEightCol4_20
end WarmCore.Intake.Light.Stream
