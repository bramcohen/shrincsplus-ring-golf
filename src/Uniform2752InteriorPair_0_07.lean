import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q7

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_07_nat :
    0x572543ea4c9bcef5e8e46eebd29e7cadd4427c80a6424197f29befa34b5889f01223201c0d5 * pairY fastJointKernel 0 7 ≤
      cs75 0 7 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 7 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_07 :
    W 0 7 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 7 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 7 * 2 ^ 200)) ≤ (cs75 0 7 : ℚ) :=
  pairBound_of_nat 0 7 0x572543ea4c9bcef5e8e46eebd29e7cadd4427c80a6424197f29befa34b5889f01223201c0d5 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_0_7 pair_0_07_nat

#print axioms pair_0_07_nat
#print axioms pair_0_07
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
