import Uniform2752FinalPProductRankCertK_5_2_D
import Uniform2752FinalPProductRankCertKGroups5
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_5_2_12 :
  CK_5_4_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 11 default))) =
  encS 152 2600 (SK_5_2.getD 12 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_4_1]
 decide +kernel
#print axioms foldK_5_2_12
theorem foldK_5_2_13 :
  CK_5_4_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 12 default))) =
  encS 152 2600 (SK_5_2.getD 13 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_4_2]
 decide +kernel
#print axioms foldK_5_2_13
theorem foldK_5_2_14 :
  CK_5_5_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 13 default))) =
  encS 152 2600 (SK_5_2.getD 14 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_5_0]
 decide +kernel
#print axioms foldK_5_2_14
theorem foldK_5_2_15 :
  CK_5_5_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 14 default))) =
  encS 152 2600 (SK_5_2.getD 15 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_5_1]
 decide +kernel
#print axioms foldK_5_2_15
theorem foldK_5_2_16 :
  CK_5_5_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 15 default))) =
  encS 152 2600 (SK_5_2.getD 16 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_5_2]
 decide +kernel
#print axioms foldK_5_2_16
theorem foldK_5_2_17 :
  CK_5_5_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6) ((encS 152 2600 (SK_5_2.getD 16 default))) =
  encS 152 2600 (SK_5_2.getD 17 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide), cgK_5_5_3]
 decide +kernel
#print axioms foldK_5_2_17
end Uniform2754.ChainDetailed.Product.RankCert
