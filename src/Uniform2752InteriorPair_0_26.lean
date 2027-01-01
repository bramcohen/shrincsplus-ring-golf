import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q26

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_26_nat :
    0x2c055044ec813a2815853f625f361753ff1d124c8c110ce1d8ab751cde7d464e817c25fb * pairY fastJointKernel 0 26 ≤
      cs75 0 26 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 26 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_26 :
    W 0 26 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 26 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 26 * 2 ^ 200)) ≤ (cs75 0 26 : ℚ) :=
  pairBound_of_nat 0 26 0x2c055044ec813a2815853f625f361753ff1d124c8c110ce1d8ab751cde7d464e817c25fb 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_0_26 pair_0_26_nat

#print axioms pair_0_26_nat
#print axioms pair_0_26
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
