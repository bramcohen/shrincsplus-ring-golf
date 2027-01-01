import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q8

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_08_nat :
    0x85946d41973b7ae699db26d5ea9bf9c95ad2a2fdf29e775a2fbfb19c7a5faf64e90b7eabcb * pairY fastJointKernel 1 8 ≤
      cs75 1 8 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 8 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_08 :
    W 1 8 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 8 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 8 * 2 ^ 200)) ≤ (cs75 1 8 : ℚ) :=
  pairBound_of_nat 1 8 0x85946d41973b7ae699db26d5ea9bf9c95ad2a2fdf29e775a2fbfb19c7a5faf64e90b7eabcb 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_8 pair_1_08_nat

#print axioms pair_1_08_nat
#print axioms pair_1_08
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
