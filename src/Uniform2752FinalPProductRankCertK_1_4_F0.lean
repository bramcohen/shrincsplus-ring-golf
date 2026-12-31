import Uniform2752FinalPProductRankCertK_1_4_D
import Uniform2752FinalPProductRankCertKGroups1
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_1_4_0 :
  CK_1_0_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2784)) (Int.ofNat (2 ^ (16 * 2784))) 1 4 0 4) ((initK 1 4 0 4)) =
  encS 120 2784 (SK_1_4.getD 0 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 4 (by decide), cgK_1_0_0]
 decide +kernel
#print axioms foldK_1_4_0
theorem foldK_1_4_1 :
  CK_1_1_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2784)) (Int.ofNat (2 ^ (16 * 2784))) 1 4 0 4) ((encS 120 2784 (SK_1_4.getD 0 default))) =
  encS 120 2784 (SK_1_4.getD 1 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 4 (by decide), cgK_1_1_0]
 decide +kernel
#print axioms foldK_1_4_1
theorem foldK_1_4_2 :
  CK_1_2_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2784)) (Int.ofNat (2 ^ (16 * 2784))) 1 4 0 4) ((encS 120 2784 (SK_1_4.getD 1 default))) =
  encS 120 2784 (SK_1_4.getD 2 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 4 (by decide), cgK_1_2_0]
 decide +kernel
#print axioms foldK_1_4_2
theorem foldK_1_4_3 :
  CK_1_3_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2784)) (Int.ofNat (2 ^ (16 * 2784))) 1 4 0 4) ((encS 120 2784 (SK_1_4.getD 2 default))) =
  encS 120 2784 (SK_1_4.getD 3 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 4 (by decide), cgK_1_3_0]
 decide +kernel
#print axioms foldK_1_4_3
theorem foldK_1_4_4 :
  CK_1_4_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2784)) (Int.ofNat (2 ^ (16 * 2784))) 1 4 0 4) ((encS 120 2784 (SK_1_4.getD 3 default))) =
  encS 120 2784 (SK_1_4.getD 4 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 4 (by decide), cgK_1_4_0]
 decide +kernel
#print axioms foldK_1_4_4
theorem foldK_1_4_5 :
  CK_1_5_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2784)) (Int.ofNat (2 ^ (16 * 2784))) 1 4 0 4) ((encS 120 2784 (SK_1_4.getD 4 default))) =
  encS 120 2784 (SK_1_4.getD 5 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 4 (by decide), cgK_1_5_0]
 decide +kernel
#print axioms foldK_1_4_5
theorem foldK_1_4_6 :
  CK_1_6_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2784)) (Int.ofNat (2 ^ (16 * 2784))) 1 4 0 4) ((encS 120 2784 (SK_1_4.getD 5 default))) =
  encS 120 2784 (SK_1_4.getD 6 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 4 (by decide), cgK_1_6_0]
 decide +kernel
#print axioms foldK_1_4_6
theorem foldK_1_4_7 :
  CK_1_7_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2784)) (Int.ofNat (2 ^ (16 * 2784))) 1 4 0 4) ((encS 120 2784 (SK_1_4.getD 6 default))) =
  encS 120 2784 (SK_1_4.getD 7 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 4 (by decide), cgK_1_7_0]
 decide +kernel
#print axioms foldK_1_4_7
end Uniform2754.ChainDetailed.Product.RankCert
