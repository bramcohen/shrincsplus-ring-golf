import Uniform2752FinalPProductRankCertK_5_3_D
import Uniform2752FinalPProductRankCertKGroups5
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_5_3_24 :
  CK_5_7_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 23 default))) =
  encS 152 2824 (SK_5_3.getD 24 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_7_2]
 decide +kernel
#print axioms foldK_5_3_24
theorem foldK_5_3_25 :
  CK_5_7_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 24 default))) =
  encS 152 2824 (SK_5_3.getD 25 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_7_3]
 decide +kernel
#print axioms foldK_5_3_25
theorem foldK_5_3_26 :
  CK_5_8_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 25 default))) =
  encS 152 2824 (SK_5_3.getD 26 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_8_0]
 decide +kernel
#print axioms foldK_5_3_26
theorem foldK_5_3_27 :
  CK_5_8_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 26 default))) =
  encS 152 2824 (SK_5_3.getD 27 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_8_1]
 decide +kernel
#print axioms foldK_5_3_27
theorem foldK_5_3_28 :
  CK_5_8_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 27 default))) =
  encS 152 2824 (SK_5_3.getD 28 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_8_2]
 decide +kernel
#print axioms foldK_5_3_28
theorem foldK_5_3_29 :
  CK_5_8_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5) ((encS 152 2824 (SK_5_3.getD 28 default))) =
  encS 152 2824 (SK_5_3.getD 29 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide), cgK_5_8_3]
 decide +kernel
#print axioms foldK_5_3_29
end Uniform2754.ChainDetailed.Product.RankCert
