import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q19

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_1_19_nat :
    0x64f582c3368c28a80be188d2fb8d10e78cdea94f17417e14b603db6aaee5ec22ac0c40859 * pairY fastJointKernel 1 19 ≤
      cs75 1 19 * (0x248fd1f7f20000000000000000000000000000 * ((16 * 2 ^ (1 : Fin 3).val) ^ 19 * 2 ^ 200)) := by
  decide +kernel

theorem pair_1_19 :
    W 1 19 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 1 19 : ℚ) /
      ((16 * 2 ^ (1 : Fin 3).val : ℚ) ^ 19 * 2 ^ 200)) ≤ (cs75 1 19 : ℚ) :=
  pairBound_of_nat 1 19 0x64f582c3368c28a80be188d2fb8d10e78cdea94f17417e14b603db6aaee5ec22ac0c40859 0x248fd1f7f20000000000000000000000000000
    (by decide) weight_1_19 pair_1_19_nat

#print axioms pair_1_19_nat
#print axioms pair_1_19
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
