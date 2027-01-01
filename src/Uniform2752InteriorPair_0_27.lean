import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q27

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_27_nat :
    0x82575cd2661ff35e1eee76b56cb9587c66076e12bb97d361ba4d1ad29ed3620f6b722d9 * pairY fastJointKernel 0 27 ≤
      cs75 0 27 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 27 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_27 :
    W 0 27 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 27 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 27 * 2 ^ 200)) ≤ (cs75 0 27 : ℚ) :=
  pairBound_of_nat 0 27 0x82575cd2661ff35e1eee76b56cb9587c66076e12bb97d361ba4d1ad29ed3620f6b722d9 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_27 pair_0_27_nat

#print axioms pair_0_27_nat
#print axioms pair_0_27
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
