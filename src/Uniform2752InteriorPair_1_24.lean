import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q24

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_24_nat :
    0x32fbe02a24dd0126f4fb97e3b850f3686037b4f1f0713387c29bda69fcc01f958f7b82cd * pairY fastJointKernel 1 24 ≤
      cs75 1 24 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 24 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_24 :
    W 1 24 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 24 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 24 * 2 ^ 200)) ≤ (cs75 1 24 : ℚ) :=
  pairBound_of_nat 1 24 0x32fbe02a24dd0126f4fb97e3b850f3686037b4f1f0713387c29bda69fcc01f958f7b82cd 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_1_24 pair_1_24_nat

#print axioms pair_1_24_nat
#print axioms pair_1_24
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
