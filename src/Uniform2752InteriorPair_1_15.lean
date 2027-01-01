import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q15

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_15_nat :
    0x5035b127a67219bf6bb33c901c33cb610fefd20b6dafa549d2fc0e85f1602623dd2dbdfa9b * pairY fastJointKernel 1 15 ≤
      cs75 1 15 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 15 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_15 :
    W 1 15 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 15 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 15 * 2 ^ 200)) ≤ (cs75 1 15 : ℚ) :=
  pairBound_of_nat 1 15 0x5035b127a67219bf6bb33c901c33cb610fefd20b6dafa549d2fc0e85f1602623dd2dbdfa9b 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_15 pair_1_15_nat

#print axioms pair_1_15_nat
#print axioms pair_1_15
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
