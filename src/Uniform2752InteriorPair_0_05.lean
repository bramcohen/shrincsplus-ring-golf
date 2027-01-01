import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q5

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_05_nat :
    0x24a748aa9256b842d0e521696b14f05264de6708b34a661ca8f0e2d6c30ad1630e96728661d * pairY fastJointKernel 0 5 ≤
      cs75 0 5 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 5 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_05 :
    W 0 5 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 5 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 5 * 2 ^ 200)) ≤ (cs75 0 5 : ℚ) :=
  pairBound_of_nat 0 5 0x24a748aa9256b842d0e521696b14f05264de6708b34a661ca8f0e2d6c30ad1630e96728661d 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_0_5 pair_0_05_nat

#print axioms pair_0_05_nat
#print axioms pair_0_05
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
