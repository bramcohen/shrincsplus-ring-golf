import Uniform2752FinalPProductRankCertK_4_0_D

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_0_r` for runs r = 12..12 of the packed
certificate for `checkShapeSlice 4 0 0 8`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem foldK_4_0_12 :
    CK_4_9_4.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 11 default))) =
    encS 144 2144 (SK_4_0.getD 12 default) := by
  decide +kernel
#print axioms foldK_4_0_12

end Uniform2754.ChainDetailed.Product.RankCert
