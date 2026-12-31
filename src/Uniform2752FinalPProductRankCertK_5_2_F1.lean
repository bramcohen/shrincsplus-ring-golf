import Uniform2752FinalPProductRankCertK_5_2_D
import Uniform2752FinalPProductRankCertKGroups5
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_5_2_6 :
  CK_5_2_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 5 default))) =
  encS 152 2600 (SK_5_2.getD 6 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_2_1]
 decide +kernel
#print axioms foldK_5_2_6
theorem foldK_5_2_7 :
  CK_5_2_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 6 default))) =
  encS 152 2600 (SK_5_2.getD 7 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_2_2]
 decide +kernel
#print axioms foldK_5_2_7
theorem foldK_5_2_8 :
  CK_5_3_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 7 default))) =
  encS 152 2600 (SK_5_2.getD 8 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_3_0]
 decide +kernel
#print axioms foldK_5_2_8
theorem foldK_5_2_9 :
  CK_5_3_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 8 default))) =
  encS 152 2600 (SK_5_2.getD 9 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_3_1]
 decide +kernel
#print axioms foldK_5_2_9
theorem foldK_5_2_10 :
  CK_5_3_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 9 default))) =
  encS 152 2600 (SK_5_2.getD 10 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_3_2]
 decide +kernel
#print axioms foldK_5_2_10
theorem foldK_5_2_11 :
  CK_5_4_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 10 default))) =
  encS 152 2600 (SK_5_2.getD 11 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_4_0]
 decide +kernel
#print axioms foldK_5_2_11
end Uniform2754.ChainDetailed.Product.RankCert
