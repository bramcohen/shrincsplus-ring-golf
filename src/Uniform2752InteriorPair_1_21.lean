import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q21

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_21_nat :
    0x3a2967f47f614ef046720b8200b4e75c0028d7591ea290e7991dcb451a4cb983b88a12bcd * pairY fastJointKernel 1 21 ≤
      cs75 1 21 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 21 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_21 :
    W 1 21 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 21 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 21 * 2 ^ 200)) ≤ (cs75 1 21 : ℚ) :=
  pairBound_of_nat 1 21 0x3a2967f47f614ef046720b8200b4e75c0028d7591ea290e7991dcb451a4cb983b88a12bcd 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_21 pair_1_21_nat

#print axioms pair_1_21_nat
#print axioms pair_1_21
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
