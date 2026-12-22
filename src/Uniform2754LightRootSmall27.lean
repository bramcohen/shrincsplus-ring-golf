import Uniform2754LightFirstLayers16
import Uniform2754LightFirstBasis27
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 16 and load 27 on the ten-layer setup `smallSetup27`, as `RootSmall21`. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first16 middle16 firstPair27)

def smallSetup27 : Setup :=
  ⟨16,27,firstPair27.1,firstPair27.2,first16,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_smallSetup27 : rootClosed smallSetup27 = true := by decide +kernel

#print axioms rootClosed_smallSetup27
end WarmCore.Intake.Light
