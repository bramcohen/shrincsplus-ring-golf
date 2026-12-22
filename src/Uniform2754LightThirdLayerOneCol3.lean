import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem thirdLayerOneCol3_20 : ∀ g, g < 10 → thirdCell20 1 3 g = true :=
  thirdCell20_of_bands 1 3 (by decide +kernel) (by decide +kernel)

#print axioms thirdLayerOneCol3_20
end WarmCore.Intake.Light.Stream
