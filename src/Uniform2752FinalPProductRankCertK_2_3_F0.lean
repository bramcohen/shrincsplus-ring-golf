import Uniform2752FinalPProductRankCertK_2_3_D
import Uniform2752FinalPProductRankCertKGroups2
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_2_3_0 :
  CK_2_0_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2568)) (Int.ofNat (2 ^ (16 * 2568))) 2 3 0 5) ((initK 2 3 0 5)) =
  encS 128 2568 (SK_2_3.getD 0 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 3 (by decide), cgK_2_0_0]
 decide +kernel
#print axioms foldK_2_3_0
theorem foldK_2_3_1 :
  CK_2_1_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2568)) (Int.ofNat (2 ^ (16 * 2568))) 2 3 0 5) ((encS 128 2568 (SK_2_3.getD 0 default))) =
  encS 128 2568 (SK_2_3.getD 1 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 3 (by decide), cgK_2_1_0]
 decide +kernel
#print axioms foldK_2_3_1
theorem foldK_2_3_2 :
  CK_2_2_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2568)) (Int.ofNat (2 ^ (16 * 2568))) 2 3 0 5) ((encS 128 2568 (SK_2_3.getD 1 default))) =
  encS 128 2568 (SK_2_3.getD 2 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 3 (by decide), cgK_2_2_0]
 decide +kernel
#print axioms foldK_2_3_2
theorem foldK_2_3_3 :
  CK_2_3_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2568)) (Int.ofNat (2 ^ (16 * 2568))) 2 3 0 5) ((encS 128 2568 (SK_2_3.getD 2 default))) =
  encS 128 2568 (SK_2_3.getD 3 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 3 (by decide), cgK_2_3_0]
 decide +kernel
#print axioms foldK_2_3_3
theorem foldK_2_3_4 :
  CK_2_4_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2568)) (Int.ofNat (2 ^ (16 * 2568))) 2 3 0 5) ((encS 128 2568 (SK_2_3.getD 3 default))) =
  encS 128 2568 (SK_2_3.getD 4 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 3 (by decide), cgK_2_4_0]
 decide +kernel
#print axioms foldK_2_3_4
theorem foldK_2_3_5 :
  CK_2_5_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2568)) (Int.ofNat (2 ^ (16 * 2568))) 2 3 0 5) ((encS 128 2568 (SK_2_3.getD 4 default))) =
  encS 128 2568 (SK_2_3.getD 5 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 3 (by decide), cgK_2_5_0]
 decide +kernel
#print axioms foldK_2_3_5
theorem foldK_2_3_6 :
  CK_2_6_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2568)) (Int.ofNat (2 ^ (16 * 2568))) 2 3 0 5) ((encS 128 2568 (SK_2_3.getD 5 default))) =
  encS 128 2568 (SK_2_3.getD 6 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 3 (by decide), cgK_2_6_0]
 decide +kernel
#print axioms foldK_2_3_6
theorem foldK_2_3_7 :
  CK_2_7_0.foldl (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2568)) (Int.ofNat (2 ^ (16 * 2568))) 2 3 0 5) ((encS 128 2568 (SK_2_3.getD 6 default))) =
  encS 128 2568 (SK_2_3.getD 7 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 2 3 (by decide), cgK_2_7_0]
 decide +kernel
#print axioms foldK_2_3_7
end Uniform2754.ChainDetailed.Product.RankCert
