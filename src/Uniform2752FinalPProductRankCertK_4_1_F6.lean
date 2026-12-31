import Uniform2752FinalPProductRankCertK_4_1_D
import Uniform2752FinalPProductRankCertKGroups4
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
theorem foldK_4_1_36 :
  CK_4_7_4.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 35 default))) =
  encS 144 2368 (SK_4_1.getD 36 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_7_4]
 decide +kernel
#print axioms foldK_4_1_36
theorem foldK_4_1_37 :
  CK_4_8_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 36 default))) =
  encS 144 2368 (SK_4_1.getD 37 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_8_0]
 decide +kernel
#print axioms foldK_4_1_37
theorem foldK_4_1_38 :
  CK_4_8_1.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 37 default))) =
  encS 144 2368 (SK_4_1.getD 38 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_8_1]
 decide +kernel
#print axioms foldK_4_1_38
theorem foldK_4_1_39 :
  CK_4_8_2.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 38 default))) =
  encS 144 2368 (SK_4_1.getD 39 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_8_2]
 decide +kernel
#print axioms foldK_4_1_39
theorem foldK_4_1_40 :
  CK_4_8_3.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 39 default))) =
  encS 144 2368 (SK_4_1.getD 40 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_8_3]
 decide +kernel
#print axioms foldK_4_1_40
theorem foldK_4_1_41 :
  CK_4_9_0.foldl (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7) ((encS 144 2368 (SK_4_1.getD 40 default))) =
  encS 144 2368 (SK_4_1.getD 41 default) := by
 rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide), cgK_4_9_0]
 decide +kernel
#print axioms foldK_4_1_41
end Uniform2754.ChainDetailed.Product.RankCert
