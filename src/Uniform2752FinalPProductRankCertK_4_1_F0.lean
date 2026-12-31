import Uniform2752FinalPProductRankCertK_4_1_D
import Uniform2752FinalPProductRankCertKGroups4
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_4_1_0 :
  CK_4_0_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((initK 4 1 0 7)) =
  encS 144 2368 (SK_4_1.getD 0 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_0_0]
 decide +kernel
#print axioms foldK_4_1_0
theorem foldK_4_1_1 :
  CK_4_0_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 0 default))) =
  encS 144 2368 (SK_4_1.getD 1 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_0_1]
 decide +kernel
#print axioms foldK_4_1_1
theorem foldK_4_1_2 :
  CK_4_0_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 1 default))) =
  encS 144 2368 (SK_4_1.getD 2 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_0_2]
 decide +kernel
#print axioms foldK_4_1_2
theorem foldK_4_1_3 :
  CK_4_0_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 2 default))) =
  encS 144 2368 (SK_4_1.getD 3 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_0_3]
 decide +kernel
#print axioms foldK_4_1_3
theorem foldK_4_1_4 :
  CK_4_1_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 3 default))) =
  encS 144 2368 (SK_4_1.getD 4 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_1_0]
 decide +kernel
#print axioms foldK_4_1_4
theorem foldK_4_1_5 :
  CK_4_1_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 4 default))) =
  encS 144 2368 (SK_4_1.getD 5 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_1_1]
 decide +kernel
#print axioms foldK_4_1_5
end Uniform2754.ChainDetailed.Product.RankCert
