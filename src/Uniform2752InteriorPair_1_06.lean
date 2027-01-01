import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q6

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_06_nat :
    0x3dd5be789d25d8c6b0a218e89339a578ee7e08d7adb06c8cb480908c74b791c5a773264d0b * pairY fastJointKernel 1 6 ≤
      cs75 1 6 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 6 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_06 :
    W 1 6 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 6 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 6 * 2 ^ 200)) ≤ (cs75 1 6 : ℚ) :=
  pairBound_of_nat 1 6 0x3dd5be789d25d8c6b0a218e89339a578ee7e08d7adb06c8cb480908c74b791c5a773264d0b 0x491fa3efe40000000000000000000000000000
    (by decide) weight_1_6 pair_1_06_nat

#print axioms pair_1_06_nat
#print axioms pair_1_06
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
