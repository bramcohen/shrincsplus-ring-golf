import Uniform2754LightFirstLayers32
import Uniform2754LightFirstBasis2132
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width 32 and load twenty-one, on the ten-layer setup `smallSetup21W32`, as
`RootSmall21`. `rootClosed_small21W32` is the whole check by kernel evaluation. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first32 middle16 firstPair21W32)

def smallSetup21W32 : Setup :=
  ⟨32,21,firstPair21W32.1,firstPair21W32.2,first32,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_small21W32 : rootClosed smallSetup21W32 = true := by decide +kernel

#print axioms rootClosed_small21W32
end WarmCore.Intake.Light
