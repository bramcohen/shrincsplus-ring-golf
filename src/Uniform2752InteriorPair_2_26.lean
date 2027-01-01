import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q26

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_26_nat :
    0x2ad08e5bb12dabaeb0eac70cef99eefa75211688185f2e4a6d51f0ebdfcf364e8b1bd29 * pairY fastJointKernel 2 26 ≤
      cs75 2 26 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 26 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_26 :
    W 2 26 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 26 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 26 * 2 ^ 200)) ≤ (cs75 2 26 : ℚ) :=
  pairBound_of_nat 2 26 0x2ad08e5bb12dabaeb0eac70cef99eefa75211688185f2e4a6d51f0ebdfcf364e8b1bd29 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_26 pair_2_26_nat

#print axioms pair_2_26_nat
#print axioms pair_2_26
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
