import Uniform2752FinalPProductRankCertK_4_0_D

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_0_r` for runs r = 0..11 of the packed
certificate for `checkShapeSlice 4 0 0 8`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem foldK_4_0_0 :
    CK_4_0_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_0_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_0_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_0_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((initK 4 0 0 8))))) =
    encS 144 2144 (SK_4_0.getD 0 default) := by
  decide +kernel
#print axioms foldK_4_0_0

theorem foldK_4_0_1 :
    CK_4_1_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_1_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_1_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_1_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 0 default)))))) =
    encS 144 2144 (SK_4_0.getD 1 default) := by
  decide +kernel
#print axioms foldK_4_0_1

theorem foldK_4_0_2 :
    CK_4_2_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_2_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_2_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 1 default))))) =
    encS 144 2144 (SK_4_0.getD 2 default) := by
  decide +kernel
#print axioms foldK_4_0_2

theorem foldK_4_0_3 :
    CK_4_3_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_3_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_3_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_2_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 2 default)))))) =
    encS 144 2144 (SK_4_0.getD 3 default) := by
  decide +kernel
#print axioms foldK_4_0_3

theorem foldK_4_0_4 :
    CK_4_4_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_4_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_3_4.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_3_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 3 default)))))) =
    encS 144 2144 (SK_4_0.getD 4 default) := by
  decide +kernel
#print axioms foldK_4_0_4

theorem foldK_4_0_5 :
    CK_4_5_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_4_4.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_4_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_4_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 4 default)))))) =
    encS 144 2144 (SK_4_0.getD 5 default) := by
  decide +kernel
#print axioms foldK_4_0_5

theorem foldK_4_0_6 :
    CK_4_5_4.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_5_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_5_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_5_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 5 default)))))) =
    encS 144 2144 (SK_4_0.getD 6 default) := by
  decide +kernel
#print axioms foldK_4_0_6

theorem foldK_4_0_7 :
    CK_4_6_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_6_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_6_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_6_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 6 default)))))) =
    encS 144 2144 (SK_4_0.getD 7 default) := by
  decide +kernel
#print axioms foldK_4_0_7

theorem foldK_4_0_8 :
    CK_4_7_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_7_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_7_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_6_4.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 7 default)))))) =
    encS 144 2144 (SK_4_0.getD 8 default) := by
  decide +kernel
#print axioms foldK_4_0_8

theorem foldK_4_0_9 :
    CK_4_8_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_7_4.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_7_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 8 default))))) =
    encS 144 2144 (SK_4_0.getD 9 default) := by
  decide +kernel
#print axioms foldK_4_0_9

theorem foldK_4_0_10 :
    CK_4_8_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_8_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_8_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 9 default))))) =
    encS 144 2144 (SK_4_0.getD 10 default) := by
  decide +kernel
#print axioms foldK_4_0_10

theorem foldK_4_0_11 :
    CK_4_9_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_9_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_9_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8)
    (CK_4_9_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8) ((encS 144 2144 (SK_4_0.getD 10 default)))))) =
    encS 144 2144 (SK_4_0.getD 11 default) := by
  decide +kernel
#print axioms foldK_4_0_11

end Uniform2754.ChainDetailed.Product.RankCert
