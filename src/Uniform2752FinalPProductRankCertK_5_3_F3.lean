import Uniform2752FinalPProductRankCertK_5_3_D
import Uniform2752FinalPProductRankCertKGroups5
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_5_3_18 :
  CK_5_6_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 17 default))) =
  encS 152 2824 (SK_5_3.getD 18 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_6_0]
 decide +kernel
#print axioms foldK_5_3_18
theorem foldK_5_3_19 :
  CK_5_6_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 18 default))) =
  encS 152 2824 (SK_5_3.getD 19 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_6_1]
 decide +kernel
#print axioms foldK_5_3_19
theorem foldK_5_3_20 :
  CK_5_6_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 19 default))) =
  encS 152 2824 (SK_5_3.getD 20 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_6_2]
 decide +kernel
#print axioms foldK_5_3_20
theorem foldK_5_3_21 :
  CK_5_6_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 20 default))) =
  encS 152 2824 (SK_5_3.getD 21 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_6_3]
 decide +kernel
#print axioms foldK_5_3_21
theorem foldK_5_3_22 :
  CK_5_7_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 21 default))) =
  encS 152 2824 (SK_5_3.getD 22 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_7_0]
 decide +kernel
#print axioms foldK_5_3_22
theorem foldK_5_3_23 :
  CK_5_7_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 22 default))) =
  encS 152 2824 (SK_5_3.getD 23 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_7_1]
 decide +kernel
#print axioms foldK_5_3_23
end Uniform2754.ChainDetailed.Product.RankCert
