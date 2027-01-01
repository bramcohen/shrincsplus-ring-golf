import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorBandTicks_q14

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem pair_0_14_nat :
    0x19111d8d8a3825664bf200fc6937f6606ffe1c37069404718dc4cd109c804d970cc4b588465 * pairY fastJointKernel 0 14 ≤
      cs75 0 14 * (0x923f47dfc80000000000000000000000000000 * ((16 * 2 ^ (0 : Fin 3).val) ^ 14 * 2 ^ 200)) := by
  decide +kernel

theorem pair_0_14 :
    W 0 14 * ((pairY (Dated.kernel (supplyOf jointLedgers)) 0 14 : ℚ) /
      ((16 * 2 ^ (0 : Fin 3).val : ℚ) ^ 14 * 2 ^ 200)) ≤ (cs75 0 14 : ℚ) :=
  pairBound_of_nat 0 14 0x19111d8d8a3825664bf200fc6937f6606ffe1c37069404718dc4cd109c804d970cc4b588465 0x923f47dfc80000000000000000000000000000
    (by decide) weight_0_14 pair_0_14_nat

#print axioms pair_0_14_nat
#print axioms pair_0_14
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
