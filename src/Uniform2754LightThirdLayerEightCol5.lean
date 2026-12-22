import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 8, column 5 of the third load 20 cube, the cells `g < 8` with `8 + 5 + g <= 20`. -/
theorem thirdLayerEightCol5_20 : ∀ g, g < 8 → thirdCell20 8 5 g = true :=
  thirdCell20_of_split 8 5 8 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerEightCol5_20
end WarmCore.Intake.Light.Stream
