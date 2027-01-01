import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q25

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_25_nat :
    0x59b959517f900e1e37edda2ea2aad2b8538afba7ef7eff282eb2393c977fcec9c6c95 * pairY fastJointKernel 1 25 ≤
      cs75 1 25 * (0x923f47dfc80000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 25 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_25 :
    W 1 25 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 25 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 25 * 2 ^ 200)) ≤ (cs75 1 25 : ℚ) :=
  pairBound_of_nat 1 25 0x59b959517f900e1e37edda2ea2aad2b8538afba7ef7eff282eb2393c977fcec9c6c95 0x923f47dfc80000000000000000000000000
    (by decide) weight_1_25 pair_1_25_nat

#print axioms pair_1_25_nat
#print axioms pair_1_25
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
