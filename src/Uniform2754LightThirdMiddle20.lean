import Uniform2754LightThirdBands20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem thirdCol4_20 : ∀ g, g < 10 → thirdCell20 0 4 g = true :=
  thirdCell20_of_bands 0 4 (by decide +kernel) (by decide +kernel)

theorem thirdCol5_20 : ∀ g, g < 10 → thirdCell20 0 5 g = true :=
  thirdCell20_of_bands 0 5 (by decide +kernel) (by decide +kernel)

#print axioms thirdCol4_20
#print axioms thirdCol5_20
end WarmCore.Intake.Light.Stream
