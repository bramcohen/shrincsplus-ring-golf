import Uniform2752FinalPProductRankCertK_4_1_D
import Uniform2752FinalPProductRankCertKGroups4
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_4_1_24 :
  CK_4_5_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 23 default))) =
  encS 144 2368 (SK_4_1.getD 24 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_5_2]
 decide +kernel
#print axioms foldK_4_1_24
theorem foldK_4_1_25 :
  CK_4_5_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 24 default))) =
  encS 144 2368 (SK_4_1.getD 25 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_5_3]
 decide +kernel
#print axioms foldK_4_1_25
theorem foldK_4_1_26 :
  CK_4_5_4.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 25 default))) =
  encS 144 2368 (SK_4_1.getD 26 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_5_4]
 decide +kernel
#print axioms foldK_4_1_26
theorem foldK_4_1_27 :
  CK_4_6_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 26 default))) =
  encS 144 2368 (SK_4_1.getD 27 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_6_0]
 decide +kernel
#print axioms foldK_4_1_27
theorem foldK_4_1_28 :
  CK_4_6_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 27 default))) =
  encS 144 2368 (SK_4_1.getD 28 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_6_1]
 decide +kernel
#print axioms foldK_4_1_28
theorem foldK_4_1_29 :
  CK_4_6_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 28 default))) =
  encS 144 2368 (SK_4_1.getD 29 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_6_2]
 decide +kernel
#print axioms foldK_4_1_29
end Uniform2754.ChainDetailed.Product.RankCert
