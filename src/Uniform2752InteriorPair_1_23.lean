import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q23

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_23_nat :
    0x6f3f3d6aedd098bfd637c0bb3762a3f07ae28a14f4be5b961863390929acf6414399028d * pairY fastJointKernel 1 23 ≤
      cs75 1 23 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 23 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_23 :
    W 1 23 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 23 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 23 * 2 ^ 200)) ≤ (cs75 1 23 : ℚ) :=
  pairBound_of_nat 1 23 0x6f3f3d6aedd098bfd637c0bb3762a3f07ae28a14f4be5b961863390929acf6414399028d 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_1_23 pair_1_23_nat

#print axioms pair_1_23_nat
#print axioms pair_1_23
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
