import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q25

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_25_nat :
    0x643aa481a72e8c5f4315ba285f3a51a55e20c6134720cd56a34f5ff8f987d54f95ba96f * pairY fastJointKernel 2 25 ≤
      cs75 2 25 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 25 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_25 :
    W 2 25 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 25 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 25 * 2 ^ 200)) ≤ (cs75 2 25 : ℚ) :=
  pairBound_of_nat 2 25 0x643aa481a72e8c5f4315ba285f3a51a55e20c6134720cd56a34f5ff8f987d54f95ba96f 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_25 pair_2_25_nat

#print axioms pair_2_25_nat
#print axioms pair_2_25
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
