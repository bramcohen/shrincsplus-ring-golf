import Uniform2754LightFirstLayers16
import Uniform2754LightFirstBasis28
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 16 and load 28 on the ten-layer setup `smallSetup28`, as `RootSmall21`. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first16 middle16 firstPair28)

def smallSetup28 : Setup :=
  ⟨16,28,firstPair28.1,firstPair28.2,first16,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_smallSetup28 : rootClosed smallSetup28 = true := by decide +kernel

#print axioms rootClosed_smallSetup28
end WarmCore.Intake.Light
