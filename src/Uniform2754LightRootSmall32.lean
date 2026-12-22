import Uniform2754LightFirstLayers32
import Uniform2754LightFirstBasis32
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width thirty-two and load twenty, on the ten-layer setup `smallSetup32`.
`rootClosed_small32` is the whole check by kernel evaluation; `rootClosed_layers` moves it to any setup with the same cuts
whose first cube agrees with `first32` below layer ten. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first32 middle16 firstPair32)

def smallSetup32 : Setup :=
  ⟨32,20,firstPair32.1,firstPair32.2,first32,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_small32 : rootClosed smallSetup32 = true := by decide +kernel

#print axioms rootClosed_small32
end WarmCore.Intake.Light
