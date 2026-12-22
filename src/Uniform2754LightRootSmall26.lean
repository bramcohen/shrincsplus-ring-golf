import Uniform2754LightFirstLayers16
import Uniform2754LightFirstBasis26
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 16 and load 26 on the ten-layer setup `smallSetup26`, as `RootSmall21`. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first16 middle16 firstPair26)

def smallSetup26 : Setup :=
  ⟨16,26,firstPair26.1,firstPair26.2,first16,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_smallSetup26 : rootClosed smallSetup26 = true := by decide +kernel

#print axioms rootClosed_smallSetup26
end WarmCore.Intake.Light
