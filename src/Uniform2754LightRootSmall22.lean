import Uniform2754LightFirstLayers16
import Uniform2754LightFirstBasis22
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width sixteen and load twenty-two, on the ten-layer setup `smallSetup22`, as
`RootSmall21`. `rootClosed_small22` is the whole check by kernel evaluation. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first16 middle16 firstPair22)

def smallSetup22 : Setup :=
  ⟨16,22,firstPair22.1,firstPair22.2,first16,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_small22 : rootClosed smallSetup22 = true := by decide +kernel

#print axioms rootClosed_small22
end WarmCore.Intake.Light
