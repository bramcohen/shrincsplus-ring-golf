import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q12

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_12_nat :
    0x524796c46d5b470160c9cdf65cdcdcf190e3b2ad0b1701681eb7fe2c1fbc9815f3dcfcd475 * pairY fastJointKernel 1 12 ≤
      cs75 1 12 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 12 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_12 :
    W 1 12 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 12 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 12 * 2 ^ 200)) ≤ (cs75 1 12 : ℚ) :=
  pairBound_of_nat 1 12 0x524796c46d5b470160c9cdf65cdcdcf190e3b2ad0b1701681eb7fe2c1fbc9815f3dcfcd475 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_1_12 pair_1_12_nat

#print axioms pair_1_12_nat
#print axioms pair_1_12
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
