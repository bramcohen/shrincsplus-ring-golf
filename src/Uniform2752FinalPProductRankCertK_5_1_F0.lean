import Uniform2752FinalPProductRankCertK_5_1_D
import Uniform2752FinalPProductRankCertKGroups5
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_5_1_0 :
  CK_5_0_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2376)) (Int.ofNat (2 ^ (16 * 2376))) 5 1 0 7) ((initK 5 1 0 7)) =
  encS 152 2376 (SK_5_1.getD 0 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 1 (by decide), cgK_5_0_0]
 decide +kernel
#print axioms foldK_5_1_0
theorem foldK_5_1_1 :
  CK_5_0_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2376)) (Int.ofNat (2 ^ (16 * 2376))) 5 1 0 7) ((encS 152 2376 (SK_5_1.getD 0 default))) =
  encS 152 2376 (SK_5_1.getD 1 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 1 (by decide), cgK_5_0_1]
 decide +kernel
#print axioms foldK_5_1_1
theorem foldK_5_1_2 :
  CK_5_1_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2376)) (Int.ofNat (2 ^ (16 * 2376))) 5 1 0 7) ((encS 152 2376 (SK_5_1.getD 1 default))) =
  encS 152 2376 (SK_5_1.getD 2 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 1 (by decide), cgK_5_1_0]
 decide +kernel
#print axioms foldK_5_1_2
theorem foldK_5_1_3 :
  CK_5_1_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2376)) (Int.ofNat (2 ^ (16 * 2376))) 5 1 0 7) ((encS 152 2376 (SK_5_1.getD 2 default))) =
  encS 152 2376 (SK_5_1.getD 3 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 1 (by decide), cgK_5_1_1]
 decide +kernel
#print axioms foldK_5_1_3
theorem foldK_5_1_4 :
  CK_5_1_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2376)) (Int.ofNat (2 ^ (16 * 2376))) 5 1 0 7) ((encS 152 2376 (SK_5_1.getD 3 default))) =
  encS 152 2376 (SK_5_1.getD 4 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 1 (by decide), cgK_5_1_2]
 decide +kernel
#print axioms foldK_5_1_4
theorem foldK_5_1_5 :
  CK_5_2_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2376)) (Int.ofNat (2 ^ (16 * 2376))) 5 1 0 7) ((encS 152 2376 (SK_5_1.getD 4 default))) =
  encS 152 2376 (SK_5_1.getD 5 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 5 1 (by decide), cgK_5_2_0]
 decide +kernel
#print axioms foldK_5_1_5
end Uniform2754.ChainDetailed.Product.RankCert
