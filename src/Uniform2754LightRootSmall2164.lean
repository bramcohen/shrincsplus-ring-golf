import Uniform2754LightFirstLayers64
import Uniform2754LightFirstBasis2164
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 64 and load twenty-one, on the ten-layer setup `smallSetup21W64`, as
`RootSmall21`. `rootClosed_small21W64` is the whole check by kernel evaluation. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first64 middle16 firstPair21W64)

def smallSetup21W64 : Setup :=
  ⟨64,21,firstPair21W64.1,firstPair21W64.2,first64,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_small21W64 : rootClosed smallSetup21W64 = true := by decide +kernel

#print axioms rootClosed_small21W64
end WarmCore.Intake.Light
