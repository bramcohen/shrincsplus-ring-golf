import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 7, column 0 of the third load 20 cube, full bands. -/
theorem thirdLayerSevenCol0_20 : ∀ g, g < 10 → thirdCell20 7 0 g = true :=
  thirdCell20_of_bands 7 0 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerSevenCol0_20
end WarmCore.Intake.Light.Stream
