import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q21

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_21_nat :
    0x3e7f21de97d120e98d205f515de18d1c7f803d4dd2844a537032b0d25b8d85fba5dd26cd * pairY fastJointKernel 2 21 ≤
      cs75 2 21 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 21 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_21 :
    W 2 21 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 21 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 21 * 2 ^ 200)) ≤ (cs75 2 21 : ℚ) :=
  pairBound_of_nat 2 21 0x3e7f21de97d120e98d205f515de18d1c7f803d4dd2844a537032b0d25b8d85fba5dd26cd 0x923f47dfc80000000000000000000000000000
    (by decide) weight_2_21 pair_2_21_nat

#print axioms pair_2_21_nat
#print axioms pair_2_21
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
