import Uniform2754LightFirstLayers16
import Uniform2754LightFirstBasis21
import Uniform2754LightRootLayers

/-! UNTESTED. The stage zero root check at width sixteen and load twenty-one, on the ten-layer setup `smallSetup21`.
`rootClosed_small21` is the whole check by kernel evaluation; `rootClosed_layers` moves it to any setup with the same cuts
whose first cube agrees with `first16` below layer ten. No `sorry`. -/
namespace WarmCore.Intake.Light
open WarmCore.Intake.Light.Stream (first16 middle16 firstPair21)

def smallSetup21 : Setup :=
  ⟨16,21,firstPair21.1,firstPair21.2,first16,middle16⟩

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem rootClosed_small21 : rootClosed smallSetup21 = true := by decide +kernel

#print axioms rootClosed_small21
end WarmCore.Intake.Light
