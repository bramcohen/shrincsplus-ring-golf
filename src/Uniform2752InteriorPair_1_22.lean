import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q22

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_22_nat :
    0x1d141202103b79c009b2a15e491c4afa96aab5569664e1b879d78ebfc22fa47670d463861 * pairY fastJointKernel 1 22 ≤
      cs75 1 22 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 22 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_22 :
    W 1 22 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 22 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 22 * 2 ^ 200)) ≤ (cs75 1 22 : ℚ) :=
  pairBound_of_nat 1 22 0x1d141202103b79c009b2a15e491c4afa96aab5569664e1b879d78ebfc22fa47670d463861 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_22 pair_1_22_nat

#print axioms pair_1_22_nat
#print axioms pair_1_22
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
