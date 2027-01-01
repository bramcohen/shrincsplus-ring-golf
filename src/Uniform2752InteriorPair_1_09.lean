import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q9

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_09_nat :
    0xa33f4721890e4de6c923af304aee74fe5f64c449a8969b17cf53694cceb08a3af40054cd77 * pairY fastJointKernel 1 9 ≤
      cs75 1 9 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 9 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_09 :
    W 1 9 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 9 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 9 * 2 ^ 200)) ≤ (cs75 1 9 : ℚ) :=
  pairBound_of_nat 1 9 0xa33f4721890e4de6c923af304aee74fe5f64c449a8969b17cf53694cceb08a3af40054cd77 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_9 pair_1_09_nat

#print axioms pair_1_09_nat
#print axioms pair_1_09
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
