import Uniform2754LightFirstLayers64
import Uniform2754LightFirstBasis2464
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 64 and load 24 on the ten-layer setup `smallSetup24W64`, as `RootSmall21`. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first64 middle16 firstPair24W64)

def smallSetup24W64 : Setup :=
  ⟨64,24,firstPair24W64.1,firstPair24W64.2,first64,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_smallSetup24W64 : rootClosed smallSetup24W64 = true := by decide +kernel

#print axioms rootClosed_smallSetup24W64
end WarmCore.Intake.Light
