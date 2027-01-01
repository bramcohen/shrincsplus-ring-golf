import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q15

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_15_nat :
    0x8598d7168e2b815bbd0255ea8a8d1a218fca30c973fff22a1b79edf4604521196a577f0587 * pairY fastJointKernel 0 15 ≤
      cs75 0 15 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 15 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_15 :
    W 0 15 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 15 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 15 * 2 ^ 200)) ≤ (cs75 0 15 : ℚ) :=
  pairBound_of_nat 0 15 0x8598d7168e2b815bbd0255ea8a8d1a218fca30c973fff22a1b79edf4604521196a577f0587 0x491fa3efe40000000000000000000000000000
    (by decide) weight_0_15 pair_0_15_nat

#print axioms pair_0_15_nat
#print axioms pair_0_15
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
