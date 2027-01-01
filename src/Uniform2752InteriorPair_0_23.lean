import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q23

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_23_nat :
    0x560505dcf63657c0d48d47d01e0201edb9563f6ae5ba5024457e9963a2881943884527e7 * pairY fastJointKernel 0 23 ≤
      cs75 0 23 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 23 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_23 :
    W 0 23 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 23 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 23 * 2 ^ 200)) ≤ (cs75 0 23 : ℚ) :=
  pairBound_of_nat 0 23 0x560505dcf63657c0d48d47d01e0201edb9563f6ae5ba5024457e9963a2881943884527e7 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_0_23 pair_0_23_nat

#print axioms pair_0_23_nat
#print axioms pair_0_23
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
