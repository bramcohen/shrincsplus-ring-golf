import Uniform2752FinalPProductRankCertK_4_1_D
import Uniform2752FinalPProductRankCertKGroups4
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_4_1_30 :
  CK_4_6_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 29 default))) =
  encS 144 2368 (SK_4_1.getD 30 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_6_3]
 decide +kernel
#print axioms foldK_4_1_30
theorem foldK_4_1_31 :
  CK_4_6_4.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 30 default))) =
  encS 144 2368 (SK_4_1.getD 31 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_6_4]
 decide +kernel
#print axioms foldK_4_1_31
theorem foldK_4_1_32 :
  CK_4_7_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 31 default))) =
  encS 144 2368 (SK_4_1.getD 32 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_7_0]
 decide +kernel
#print axioms foldK_4_1_32
theorem foldK_4_1_33 :
  CK_4_7_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 32 default))) =
  encS 144 2368 (SK_4_1.getD 33 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_7_1]
 decide +kernel
#print axioms foldK_4_1_33
theorem foldK_4_1_34 :
  CK_4_7_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 33 default))) =
  encS 144 2368 (SK_4_1.getD 34 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_7_2]
 decide +kernel
#print axioms foldK_4_1_34
theorem foldK_4_1_35 :
  CK_4_7_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 34 default))) =
  encS 144 2368 (SK_4_1.getD 35 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_7_3]
 decide +kernel
#print axioms foldK_4_1_35
end Uniform2754.ChainDetailed.Product.RankCert
