import Uniform2754LightFirstLayers16
import Uniform2754LightFirstBasis23
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 16 and load 23 on the ten-layer setup `smallSetup23`, as `RootSmall21`. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first16 middle16 firstPair23)

def smallSetup23 : Setup :=
  ⟨16,23,firstPair23.1,firstPair23.2,first16,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_smallSetup23 : rootClosed smallSetup23 = true := by decide +kernel

#print axioms rootClosed_smallSetup23
end WarmCore.Intake.Light
