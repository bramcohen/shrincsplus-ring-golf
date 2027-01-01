import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q21

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_21_nat :
    0xd9eeaceb4e59c844d16ab32879863c546441436b1719a1be080bf9724026034e95aff3eb * pairY fastJointKernel 0 21 ≤
      cs75 0 21 * (0x1247e8fbf90000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 21 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_21 :
    W 0 21 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 21 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 21 * 2 ^ 200)) ≤ (cs75 0 21 : ℚ) :=
  pairBound_of_nat 0 21 0xd9eeaceb4e59c844d16ab32879863c546441436b1719a1be080bf9724026034e95aff3eb 0x1247e8fbf90000000000000000000000000000
    (by decide) weight_0_21 pair_0_21_nat

#print axioms pair_0_21_nat
#print axioms pair_0_21
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
