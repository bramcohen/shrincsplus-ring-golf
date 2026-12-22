import Uniform2754LightFirstLayers32
import Uniform2754LightFirstBasis2532
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 32 and load 25 on the ten-layer setup `smallSetup25W32`, as `RootSmall21`. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first32 middle16 firstPair25W32)

def smallSetup25W32 : Setup :=
  ⟨32,25,firstPair25W32.1,firstPair25W32.2,first32,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_smallSetup25W32 : rootClosed smallSetup25W32 = true := by decide +kernel

#print axioms rootClosed_smallSetup25W32
end WarmCore.Intake.Light
