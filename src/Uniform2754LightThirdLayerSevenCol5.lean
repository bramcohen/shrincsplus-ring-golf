import Uniform2754LightThirdBounds20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 7, column 5 of the third load 20 cube, the cells `g < 9` with `7 + 5 + g <= 20`. -/
theorem thirdLayerSevenCol5_20 : ∀ g, g < 9 → thirdCell20 7 5 g = true :=
  thirdCell20_of_split 7 5 9 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSevenCol5_20
end WarmCore.Intake.Light.Stream
