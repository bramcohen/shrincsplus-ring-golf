import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q20

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_20_nat :
    0x3785d2a702e8b3a704c43b8ab701cc6ff81f211edd349a6aaf472a00d8bd2269069d7286b * pairY fastJointKernel 1 20 ≤
      cs75 1 20 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 20 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_20 :
    W 1 20 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 20 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 20 * 2 ^ 200)) ≤ (cs75 1 20 : ℚ) :=
  pairBound_of_nat 1 20 0x3785d2a702e8b3a704c43b8ab701cc6ff81f211edd349a6aaf472a00d8bd2269069d7286b 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_1_20 pair_1_20_nat

#print axioms pair_1_20_nat
#print axioms pair_1_20
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
