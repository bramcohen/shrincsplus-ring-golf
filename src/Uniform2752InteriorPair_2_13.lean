import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q13

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_13_nat :
    0x114dad1bd4bc0c38e3c9e23db5dfe92b723996e62262b0c5ea67a931aec50a782a08983641 * pairY fastJointKernel 2 13 ≤
      cs75 2 13 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 13 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_13 :
    W 2 13 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 13 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 13 * 2 ^ 200)) ≤ (cs75 2 13 : ℚ) :=
  pairBound_of_nat 2 13 0x114dad1bd4bc0c38e3c9e23db5dfe92b723996e62262b0c5ea67a931aec50a782a08983641 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_13 pair_2_13_nat

#print axioms pair_2_13_nat
#print axioms pair_2_13
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
