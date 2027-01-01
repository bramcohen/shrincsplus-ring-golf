import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q5

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_05_nat :
    0x3e0fce22aa39e10888fbfb3fecd32e86434e9f8146823c9b3b41ccc8062fd49eaf82cbe1d * pairY fastJointKernel 2 5 ≤
      cs75 2 5 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 5 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_05 :
    W 2 5 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 5 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 5 * 2 ^ 200)) ≤ (cs75 2 5 : ℚ) :=
  pairBound_of_nat 2 5 0x3e0fce22aa39e10888fbfb3fecd32e86434e9f8146823c9b3b41ccc8062fd49eaf82cbe1d 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_5 pair_2_05_nat

#print axioms pair_2_05_nat
#print axioms pair_2_05
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
