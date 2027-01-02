import Uniform2752FinalPProductRankCertK_0_0_D

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_0_0_r` for runs r = 0..8 of the packed
certificate for `checkShapeSlice 0 0 0 8`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem foldK_0_0_0 :
    CK_0_0_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) ((initK 0 0 0 8)) =
    encS 120 1816 (SK_0_0.getD 0 default) := by
  decide +kernel
#print axioms foldK_0_0_0

theorem foldK_0_0_1 :
    CK_0_1_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) ((encS 120 1816 (SK_0_0.getD 0 default))) =
    encS 120 1816 (SK_0_0.getD 1 default) := by
  decide +kernel
#print axioms foldK_0_0_1

theorem foldK_0_0_2 :
    CK_0_2_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) ((encS 120 1816 (SK_0_0.getD 1 default))) =
    encS 120 1816 (SK_0_0.getD 2 default) := by
  decide +kernel
#print axioms foldK_0_0_2

theorem foldK_0_0_3 :
    CK_0_3_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) ((encS 120 1816 (SK_0_0.getD 2 default))) =
    encS 120 1816 (SK_0_0.getD 3 default) := by
  decide +kernel
#print axioms foldK_0_0_3

theorem foldK_0_0_4 :
    CK_0_4_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) ((encS 120 1816 (SK_0_0.getD 3 default))) =
    encS 120 1816 (SK_0_0.getD 4 default) := by
  decide +kernel
#print axioms foldK_0_0_4

theorem foldK_0_0_5 :
    CK_0_5_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) ((encS 120 1816 (SK_0_0.getD 4 default))) =
    encS 120 1816 (SK_0_0.getD 5 default) := by
  decide +kernel
#print axioms foldK_0_0_5

theorem foldK_0_0_6 :
    CK_0_6_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) ((encS 120 1816 (SK_0_0.getD 5 default))) =
    encS 120 1816 (SK_0_0.getD 6 default) := by
  decide +kernel
#print axioms foldK_0_0_6

theorem foldK_0_0_7 :
    CK_0_7_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) ((encS 120 1816 (SK_0_0.getD 6 default))) =
    encS 120 1816 (SK_0_0.getD 7 default) := by
  decide +kernel
#print axioms foldK_0_0_7

theorem foldK_0_0_8 :
    CK_0_8_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8) ((encS 120 1816 (SK_0_0.getD 7 default))) =
    encS 120 1816 (SK_0_0.getD 8 default) := by
  decide +kernel
#print axioms foldK_0_0_8

end Uniform2754.ChainDetailed.Product.RankCert
