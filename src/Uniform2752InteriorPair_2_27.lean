import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q27

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_2_27_nat :
    0x46725fc7207130894f307effad0968b2aaf1d4776ee26c7d5e8e309e7f7eb1681dffef * pairY fastJointKernel 2 27 ≤
      cs75 2 27 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (2 : Fin 3).val) ^ 27 * 2 ^ 200)) := by
  decide +kernel

theorem pair_2_27 :
    W 2 27 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 2 27 : ℚ) /
      ((16 * 2 ^ (2 : Fin 3).val : ℚ) ^ 27 * 2 ^ 200)) ≤ (cs75 2 27 : ℚ) :=
  pairBound_of_nat 2 27 0x46725fc7207130894f307effad0968b2aaf1d4776ee26c7d5e8e309e7f7eb1681dffef 0x491fa3efe40000000000000000000000000000
    (by decide) weight_2_27 pair_2_27_nat

#print axioms pair_2_27_nat
#print axioms pair_2_27
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
