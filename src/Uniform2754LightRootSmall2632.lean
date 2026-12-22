import Uniform2754LightFirstLayers32
import Uniform2754LightFirstBasis2632
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 32 and load 26 on the ten-layer setup `smallSetup26W32`, as `RootSmall21`. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first32 middle16 firstPair26W32)

def smallSetup26W32 : Setup :=
  ⟨32,26,firstPair26W32.1,firstPair26W32.2,first32,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_smallSetup26W32 : rootClosed smallSetup26W32 = true := by decide +kernel

#print axioms rootClosed_smallSetup26W32
end WarmCore.Intake.Light
