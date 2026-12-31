import Uniform2752FinalPProductRankCertK_1_3_D
import Uniform2752FinalPProductRankCertKGroups1
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_1_3_0 :
  CK_1_0_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2560)) (Int.ofNat (2 ^ (16 * 2560))) 1 3 0 5) ((initK 1 3 0 5)) =
  encS 120 2560 (SK_1_3.getD 0 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 3 (by decide), cgK_1_0_0]
 decide +kernel
#print axioms foldK_1_3_0
theorem foldK_1_3_1 :
  CK_1_1_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2560)) (Int.ofNat (2 ^ (16 * 2560))) 1 3 0 5) ((encS 120 2560 (SK_1_3.getD 0 default))) =
  encS 120 2560 (SK_1_3.getD 1 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 3 (by decide), cgK_1_1_0]
 decide +kernel
#print axioms foldK_1_3_1
theorem foldK_1_3_2 :
  CK_1_2_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2560)) (Int.ofNat (2 ^ (16 * 2560))) 1 3 0 5) ((encS 120 2560 (SK_1_3.getD 1 default))) =
  encS 120 2560 (SK_1_3.getD 2 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 3 (by decide), cgK_1_2_0]
 decide +kernel
#print axioms foldK_1_3_2
theorem foldK_1_3_3 :
  CK_1_3_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2560)) (Int.ofNat (2 ^ (16 * 2560))) 1 3 0 5) ((encS 120 2560 (SK_1_3.getD 2 default))) =
  encS 120 2560 (SK_1_3.getD 3 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 3 (by decide), cgK_1_3_0]
 decide +kernel
#print axioms foldK_1_3_3
theorem foldK_1_3_4 :
  CK_1_4_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2560)) (Int.ofNat (2 ^ (16 * 2560))) 1 3 0 5) ((encS 120 2560 (SK_1_3.getD 3 default))) =
  encS 120 2560 (SK_1_3.getD 4 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 3 (by decide), cgK_1_4_0]
 decide +kernel
#print axioms foldK_1_3_4
theorem foldK_1_3_5 :
  CK_1_5_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2560)) (Int.ofNat (2 ^ (16 * 2560))) 1 3 0 5) ((encS 120 2560 (SK_1_3.getD 4 default))) =
  encS 120 2560 (SK_1_3.getD 5 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 3 (by decide), cgK_1_5_0]
 decide +kernel
#print axioms foldK_1_3_5
theorem foldK_1_3_6 :
  CK_1_6_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2560)) (Int.ofNat (2 ^ (16 * 2560))) 1 3 0 5) ((encS 120 2560 (SK_1_3.getD 5 default))) =
  encS 120 2560 (SK_1_3.getD 6 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 3 (by decide), cgK_1_6_0]
 decide +kernel
#print axioms foldK_1_3_6
theorem foldK_1_3_7 :
  CK_1_7_0.foldl (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2560)) (Int.ofNat (2 ^ (16 * 2560))) 1 3 0 5) ((encS 120 2560 (SK_1_3.getD 6 default))) =
  encS 120 2560 (SK_1_3.getD 7 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 1 3 (by decide), cgK_1_7_0]
 decide +kernel
#print axioms foldK_1_3_7
end Uniform2754.ChainDetailed.Product.RankCert
