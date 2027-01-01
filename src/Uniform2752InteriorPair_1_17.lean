import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q17

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_17_nat :
    0x11d675db2d95edf907d01af44d4f3b50a716b60072f34ccc9e5256e8acce168e04ae9c0475 * pairY fastJointKernel 1 17 ≤
      cs75 1 17 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 17 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_17 :
    W 1 17 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 17 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 17 * 2 ^ 200)) ≤ (cs75 1 17 : ℚ) :=
  pairBound_of_nat 1 17 0x11d675db2d95edf907d01af44d4f3b50a716b60072f34ccc9e5256e8acce168e04ae9c0475 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_1_17 pair_1_17_nat

#print axioms pair_1_17_nat
#print axioms pair_1_17
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
