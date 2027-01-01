import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q22

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_22_nat :
    0x3f19d9331496fff18fdfb0342f4cf18630a0b697131c74b538530ab9b884b3d896cbefd1 * pairY fastJointKernel 2 22 ≤
      cs75 2 22 * (0x1247e8fbf900000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 22 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_22 :
    W 2 22 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 22 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 22 * 2 ^ 200)) ≤ (cs75 2 22 : ℚ) :=
  pairBound_of_nat 2 22 0x3f19d9331496fff18fdfb0342f4cf18630a0b697131c74b538530ab9b884b3d896cbefd1 0x1247e8fbf900000000000000000000000000000
    (by decide) weight_2_22 pair_2_22_nat

#print axioms pair_2_22_nat
#print axioms pair_2_22
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
