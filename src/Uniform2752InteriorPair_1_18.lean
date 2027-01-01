import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q18

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_18_nat :
    0x57330524d7978db681240f054e50e4c730ea9405f1a47c3d8bb25ace21c4442b9fbbd3327 * pairY fastJointKernel 1 18 ≤
      cs75 1 18 * (0x1247e8fbf90000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 18 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_18 :
    W 1 18 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 18 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 18 * 2 ^ 200)) ≤ (cs75 1 18 : ℚ) :=
  pairBound_of_nat 1 18 0x57330524d7978db681240f054e50e4c730ea9405f1a47c3d8bb25ace21c4442b9fbbd3327 0x1247e8fbf90000000000000000000000000000
    (by decide) weight_1_18 pair_1_18_nat

#print axioms pair_1_18_nat
#print axioms pair_1_18
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
