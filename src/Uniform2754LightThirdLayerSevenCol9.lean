import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 7, column 9 of the third load 20 cube, the cells `g < 5` with `7 + 9 + g <= 20`. -/
theorem thirdLayerSevenCol9_20 : ∀ g, g < 5 → thirdCell20 7 9 g = true :=
  thirdCell20_of_split 7 9 5 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSevenCol9_20
end WarmCore.Intake.Light.Stream
