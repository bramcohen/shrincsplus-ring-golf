import Uniform2752FinalPProductRankCertK_4_4_D0
import Uniform2752FinalPProductRankCertKGroups4
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_4_4_12 :
  CK_4_3_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_0.getD 11 default))) =
  encS 152 3048 (SK_4_4_0.getD 12 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_3_0]
 decide +kernel
#print axioms foldK_4_4_12
theorem foldK_4_4_13 :
  CK_4_3_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_0.getD 12 default))) =
  encS 152 3048 (SK_4_4_0.getD 13 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_3_1]
 decide +kernel
#print axioms foldK_4_4_13
theorem foldK_4_4_14 :
  CK_4_3_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_0.getD 13 default))) =
  encS 152 3048 (SK_4_4_0.getD 14 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_3_2]
 decide +kernel
#print axioms foldK_4_4_14
theorem foldK_4_4_15 :
  CK_4_3_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_0.getD 14 default))) =
  encS 152 3048 (SK_4_4_0.getD 15 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_3_3]
 decide +kernel
#print axioms foldK_4_4_15
theorem foldK_4_4_16 :
  CK_4_3_4.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_0.getD 15 default))) =
  encS 152 3048 (SK_4_4_0.getD 16 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_3_4]
 decide +kernel
#print axioms foldK_4_4_16
theorem foldK_4_4_17 :
  CK_4_4_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_0.getD 16 default))) =
  encS 152 3048 (SK_4_4_0.getD 17 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_4_0]
 decide +kernel
#print axioms foldK_4_4_17
end Uniform2754.ChainDetailed.Product.RankCert
