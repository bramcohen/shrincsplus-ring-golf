import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 5, column 2 of the third load 20 cube, full bands. -/
theorem thirdLayerFiveCol2_20 : ∀ g, g < 10 → thirdCell20 5 2 g = true :=
  thirdCell20_of_bands 5 2 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerFiveCol2_20
end WarmCore.Intake.Light.Stream
