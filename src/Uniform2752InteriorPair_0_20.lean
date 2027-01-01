import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q20

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_20_nat :
    0x727e775fdaf1a5f596cff907d432119d4d6b570d32942c08be02a91b95bed0e7f5b187885 * pairY fastJointKernel 0 20 ≤
      cs75 0 20 * (0x491fa3efe40000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 20 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_20 :
    W 0 20 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 20 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 20 * 2 ^ 200)) ≤ (cs75 0 20 : ℚ) :=
  pairBound_of_nat 0 20 0x727e775fdaf1a5f596cff907d432119d4d6b570d32942c08be02a91b95bed0e7f5b187885 0x491fa3efe40000000000000000000000000000
    (by decide) weight_0_20 pair_0_20_nat

#print axioms pair_0_20_nat
#print axioms pair_0_20
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
