import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q14

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_14_nat :
    0xdba1deda048e2778b71e3fa9186ac0dbe1ecc5394d549219320b4bcae8bdefe923c331a11 * pairY fastJointKernel 2 14 ≤
      cs75 2 14 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 14 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_14 :
    W 2 14 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 14 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 14 * 2 ^ 200)) ≤ (cs75 2 14 : ℚ) :=
  pairBound_of_nat 2 14 0xdba1deda048e2778b71e3fa9186ac0dbe1ecc5394d549219320b4bcae8bdefe923c331a11 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_14 pair_2_14_nat

#print axioms pair_2_14_nat
#print axioms pair_2_14
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
