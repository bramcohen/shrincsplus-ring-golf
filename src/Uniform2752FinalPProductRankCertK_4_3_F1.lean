import Uniform2752FinalPProductRankCertK_4_3_D0
import Uniform2752FinalPProductRankCertKGroups4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_3_r` for runs r = 6..11 of the packed
certificate for `checkShapeSlice 4 3 0 5`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_4_3_6 :
    CK_4_1_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 5 default))) =
    encS 152 2824 (SK_4_3_0.getD 6 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_1_2]
  decide +kernel
#print axioms foldK_4_3_6

theorem foldK_4_3_7 :
    CK_4_1_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 6 default))) =
    encS 152 2824 (SK_4_3_0.getD 7 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_1_3]
  decide +kernel
#print axioms foldK_4_3_7

theorem foldK_4_3_8 :
    CK_4_2_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 7 default))) =
    encS 152 2824 (SK_4_3_0.getD 8 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_2_0]
  decide +kernel
#print axioms foldK_4_3_8

theorem foldK_4_3_9 :
    CK_4_2_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 8 default))) =
    encS 152 2824 (SK_4_3_0.getD 9 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_2_1]
  decide +kernel
#print axioms foldK_4_3_9

theorem foldK_4_3_10 :
    CK_4_2_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 9 default))) =
    encS 152 2824 (SK_4_3_0.getD 10 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_2_2]
  decide +kernel
#print axioms foldK_4_3_10

theorem foldK_4_3_11 :
    CK_4_2_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 10 default))) =
    encS 152 2824 (SK_4_3_0.getD 11 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_2_3]
  decide +kernel
#print axioms foldK_4_3_11

end Uniform2754.ChainDetailed.Product.RankCert
