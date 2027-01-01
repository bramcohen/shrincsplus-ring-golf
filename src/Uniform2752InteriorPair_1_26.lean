import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q26

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_26_nat :
    0x4be9f37fae78326e0864158b4f67daf805c874bdecf1848c9b0a99448d86fbfd0a08541 * pairY fastJointKernel 1 26 ≤
      cs75 1 26 * (0x1247e8fbf90000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 26 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_26 :
    W 1 26 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 26 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 26 * 2 ^ 200)) ≤ (cs75 1 26 : ℚ) :=
  pairBound_of_nat 1 26 0x4be9f37fae78326e0864158b4f67daf805c874bdecf1848c9b0a99448d86fbfd0a08541 0x1247e8fbf90000000000000000000000000000
    (by decide) weight_1_26 pair_1_26_nat

#print axioms pair_1_26_nat
#print axioms pair_1_26
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
