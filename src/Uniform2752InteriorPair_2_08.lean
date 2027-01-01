import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q8

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_08_nat :
    0x7e842afb2c745a94a8eca538ccb16d642f71fbdc03aa06ecb7394103c7b749bacedd694a5 * pairY fastJointKernel 2 8 ≤
      cs75 2 8 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 8 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_08 :
    W 2 8 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 8 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 8 * 2 ^ 200)) ≤ (cs75 2 8 : ℚ) :=
  pairBound_of_nat 2 8 0x7e842afb2c745a94a8eca538ccb16d642f71fbdc03aa06ecb7394103c7b749bacedd694a5 0x923f47dfc80000000000000000000000000000
    (by decide) weight_2_8 pair_2_08_nat

#print axioms pair_2_08_nat
#print axioms pair_2_08
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
