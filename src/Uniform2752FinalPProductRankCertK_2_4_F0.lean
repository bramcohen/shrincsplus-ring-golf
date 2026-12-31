import Uniform2752FinalPProductRankCertK_2_4_D
import Uniform2752FinalPProductRankCertKGroups2
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_2_4_0 :
  CK_2_0_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2792)) (Int.ofNat (2 ^ (16 * 2792))) 2 4 0 4) ((initK 2 4 0 4)) =
  encS 128 2792 (SK_2_4.getD 0 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 4 (by decide), cgK_2_0_0]
 decide +kernel
#print axioms foldK_2_4_0
theorem foldK_2_4_1 :
  CK_2_1_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2792)) (Int.ofNat (2 ^ (16 * 2792))) 2 4 0 4) ((encS 128 2792 (SK_2_4.getD 0 default))) =
  encS 128 2792 (SK_2_4.getD 1 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 4 (by decide), cgK_2_1_0]
 decide +kernel
#print axioms foldK_2_4_1
theorem foldK_2_4_2 :
  CK_2_2_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2792)) (Int.ofNat (2 ^ (16 * 2792))) 2 4 0 4) ((encS 128 2792 (SK_2_4.getD 1 default))) =
  encS 128 2792 (SK_2_4.getD 2 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 4 (by decide), cgK_2_2_0]
 decide +kernel
#print axioms foldK_2_4_2
theorem foldK_2_4_3 :
  CK_2_3_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2792)) (Int.ofNat (2 ^ (16 * 2792))) 2 4 0 4) ((encS 128 2792 (SK_2_4.getD 2 default))) =
  encS 128 2792 (SK_2_4.getD 3 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 4 (by decide), cgK_2_3_0]
 decide +kernel
#print axioms foldK_2_4_3
theorem foldK_2_4_4 :
  CK_2_4_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2792)) (Int.ofNat (2 ^ (16 * 2792))) 2 4 0 4) ((encS 128 2792 (SK_2_4.getD 3 default))) =
  encS 128 2792 (SK_2_4.getD 4 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 4 (by decide), cgK_2_4_0]
 decide +kernel
#print axioms foldK_2_4_4
theorem foldK_2_4_5 :
  CK_2_5_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2792)) (Int.ofNat (2 ^ (16 * 2792))) 2 4 0 4) ((encS 128 2792 (SK_2_4.getD 4 default))) =
  encS 128 2792 (SK_2_4.getD 5 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 4 (by decide), cgK_2_5_0]
 decide +kernel
#print axioms foldK_2_4_5
theorem foldK_2_4_6 :
  CK_2_6_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2792)) (Int.ofNat (2 ^ (16 * 2792))) 2 4 0 4) ((encS 128 2792 (SK_2_4.getD 5 default))) =
  encS 128 2792 (SK_2_4.getD 6 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 4 (by decide), cgK_2_6_0]
 decide +kernel
#print axioms foldK_2_4_6
theorem foldK_2_4_7 :
  CK_2_7_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2792)) (Int.ofNat (2 ^ (16 * 2792))) 2 4 0 4) ((encS 128 2792 (SK_2_4.getD 6 default))) =
  encS 128 2792 (SK_2_4.getD 7 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 4 (by decide), cgK_2_7_0]
 decide +kernel
#print axioms foldK_2_4_7
end Uniform2754.ChainDetailed.Product.RankCert
