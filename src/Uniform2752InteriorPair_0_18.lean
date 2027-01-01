import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q18

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_18_nat :
    0x3675d5d47d5834c676436b6a58076bcb2c123940806488ea076fc05027eefb6a1765a0c5bb * pairY fastJointKernel 0 18 ≤
      cs75 0 18 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 18 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_18 :
    W 0 18 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 18 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 18 * 2 ^ 200)) ≤ (cs75 0 18 : ℚ) :=
  pairBound_of_nat 0 18 0x3675d5d47d5834c676436b6a58076bcb2c123940806488ea076fc05027eefb6a1765a0c5bb 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_18 pair_0_18_nat

#print axioms pair_0_18_nat
#print axioms pair_0_18
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
