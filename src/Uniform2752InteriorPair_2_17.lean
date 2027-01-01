import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q17

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_17_nat :
    0x49bf99c0f91906976e8073ef864d28c4f71a2545d99b73c003401ab10a9817d82f10d7a95 * pairY fastJointKernel 2 17 ≤
      cs75 2 17 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 17 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_17 :
    W 2 17 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 17 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 17 * 2 ^ 200)) ≤ (cs75 2 17 : ℚ) :=
  pairBound_of_nat 2 17 0x49bf99c0f91906976e8073ef864d28c4f71a2545d99b73c003401ab10a9817d82f10d7a95 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_17 pair_2_17_nat

#print axioms pair_2_17_nat
#print axioms pair_2_17
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
