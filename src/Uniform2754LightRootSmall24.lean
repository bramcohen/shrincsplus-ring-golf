import Uniform2754LightFirstLayers16
import Uniform2754LightFirstBasis24
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 16 and load 24 on the ten-layer setup `smallSetup24`, as `RootSmall21`. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first16 middle16 firstPair24)

def smallSetup24 : Setup :=
  ⟨16,24,firstPair24.1,firstPair24.2,first16,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_smallSetup24 : rootClosed smallSetup24 = true := by decide +kernel

#print axioms rootClosed_smallSetup24
end WarmCore.Intake.Light
