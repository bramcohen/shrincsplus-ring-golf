import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer three, column 7 of the third load 20 cube, from the band lists as in layer one. -/
theorem thirdLayerThreeCol7_20 : ∀ g, g < 10 → thirdCell20 3 7 g = true :=
  thirdCell20_of_bands 3 7 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerThreeCol7_20
end WarmCore.Intake.Light.Stream
