import Uniform2752FinalPProductRankCertK_1_0_D

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_1_0_r` for runs r = 0..7 of the packed
certificate for `checkShapeSlice 1 0 0 8`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem foldK_1_0_0 :
    CK_1_0_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1896)) (Int.ofNat (2 ^ (16 * 1896))) 1 0 0 8) ((initK 1 0 0 8)) =
    encS 120 1896 (SK_1_0.getD 0 default) := by
  decide +kernel
#print axioms foldK_1_0_0

theorem foldK_1_0_1 :
    CK_1_1_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1896)) (Int.ofNat (2 ^ (16 * 1896))) 1 0 0 8) ((encS 120 1896 (SK_1_0.getD 0 default))) =
    encS 120 1896 (SK_1_0.getD 1 default) := by
  decide +kernel
#print axioms foldK_1_0_1

theorem foldK_1_0_2 :
    CK_1_2_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1896)) (Int.ofNat (2 ^ (16 * 1896))) 1 0 0 8) ((encS 120 1896 (SK_1_0.getD 1 default))) =
    encS 120 1896 (SK_1_0.getD 2 default) := by
  decide +kernel
#print axioms foldK_1_0_2

theorem foldK_1_0_3 :
    CK_1_3_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1896)) (Int.ofNat (2 ^ (16 * 1896))) 1 0 0 8) ((encS 120 1896 (SK_1_0.getD 2 default))) =
    encS 120 1896 (SK_1_0.getD 3 default) := by
  decide +kernel
#print axioms foldK_1_0_3

theorem foldK_1_0_4 :
    CK_1_4_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1896)) (Int.ofNat (2 ^ (16 * 1896))) 1 0 0 8) ((encS 120 1896 (SK_1_0.getD 3 default))) =
    encS 120 1896 (SK_1_0.getD 4 default) := by
  decide +kernel
#print axioms foldK_1_0_4

theorem foldK_1_0_5 :
    CK_1_5_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1896)) (Int.ofNat (2 ^ (16 * 1896))) 1 0 0 8) ((encS 120 1896 (SK_1_0.getD 4 default))) =
    encS 120 1896 (SK_1_0.getD 5 default) := by
  decide +kernel
#print axioms foldK_1_0_5

theorem foldK_1_0_6 :
    CK_1_6_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1896)) (Int.ofNat (2 ^ (16 * 1896))) 1 0 0 8) ((encS 120 1896 (SK_1_0.getD 5 default))) =
    encS 120 1896 (SK_1_0.getD 6 default) := by
  decide +kernel
#print axioms foldK_1_0_6

theorem foldK_1_0_7 :
    CK_1_7_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1896)) (Int.ofNat (2 ^ (16 * 1896))) 1 0 0 8) ((encS 120 1896 (SK_1_0.getD 6 default))) =
    encS 120 1896 (SK_1_0.getD 7 default) := by
  decide +kernel
#print axioms foldK_1_0_7

end Uniform2754.ChainDetailed.Product.RankCert
