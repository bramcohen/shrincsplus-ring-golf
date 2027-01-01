import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q6

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_06_nat :
    0x72e0c01edf2653bf3148a21c4c8ee6ed087c474a408f1d81aa618fc44fbd5edfc4556aa77 * pairY fastJointKernel 2 6 ≤
      cs75 2 6 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 6 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_06 :
    W 2 6 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 6 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 6 * 2 ^ 200)) ≤ (cs75 2 6 : ℚ) :=
  pairBound_of_nat 2 6 0x72e0c01edf2653bf3148a21c4c8ee6ed087c474a408f1d81aa618fc44fbd5edfc4556aa77 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_6 pair_2_06_nat

#print axioms pair_2_06_nat
#print axioms pair_2_06
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
