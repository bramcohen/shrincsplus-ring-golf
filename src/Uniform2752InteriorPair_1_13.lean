import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q13

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_13_nat :
    0x8b3b0b4f16b3c7a03506d08076a2ad2f0e6e1e93be578974e52c4e07359a8e9d7354d737ad * pairY fastJointKernel 1 13 ≤
      cs75 1 13 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 13 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_13 :
    W 1 13 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 13 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 13 * 2 ^ 200)) ≤ (cs75 1 13 : ℚ) :=
  pairBound_of_nat 1 13 0x8b3b0b4f16b3c7a03506d08076a2ad2f0e6e1e93be578974e52c4e07359a8e9d7354d737ad 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_13 pair_1_13_nat

#print axioms pair_1_13_nat
#print axioms pair_1_13
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
