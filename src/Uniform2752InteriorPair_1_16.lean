import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q16

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_16_nat :
    0x1b91db54b0e85a2770cd21af6ccd1a205f8919b7f7dda26c2eab68607a9543d685bf2fd8cb * pairY fastJointKernel 1 16 ≤
      cs75 1 16 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 16 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_16 :
    W 1 16 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 16 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 16 * 2 ^ 200)) ≤ (cs75 1 16 : ℚ) :=
  pairBound_of_nat 1 16 0x1b91db54b0e85a2770cd21af6ccd1a205f8919b7f7dda26c2eab68607a9543d685bf2fd8cb 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_1_16 pair_1_16_nat

#print axioms pair_1_16_nat
#print axioms pair_1_16
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
