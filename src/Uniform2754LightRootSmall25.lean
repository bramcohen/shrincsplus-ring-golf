import Uniform2754LightFirstLayers16
import Uniform2754LightFirstBasis25
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 16 and load 25 on the ten-layer setup `smallSetup25`, as `RootSmall21`. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first16 middle16 firstPair25)

def smallSetup25 : Setup :=
  ⟨16,25,firstPair25.1,firstPair25.2,first16,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_smallSetup25 : rootClosed smallSetup25 = true := by decide +kernel

#print axioms rootClosed_smallSetup25
end WarmCore.Intake.Light
