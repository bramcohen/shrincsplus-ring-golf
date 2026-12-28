import Uniform2752FinalPProductRankCertK_4_3_D0
import Uniform2752FinalPProductRankCertKGroups4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_3_r` for runs r = 0..5 of the packed
certificate for `checkShapeSlice 4 3 0 5`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_4_3_0 :
    CK_4_0_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((initK 4 3 0 5)) =
    encS 152 2824 (SK_4_3_0.getD 0 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_0_0]
  decide +kernel
#print axioms foldK_4_3_0

theorem foldK_4_3_1 :
    CK_4_0_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 0 default))) =
    encS 152 2824 (SK_4_3_0.getD 1 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_0_1]
  decide +kernel
#print axioms foldK_4_3_1

theorem foldK_4_3_2 :
    CK_4_0_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 1 default))) =
    encS 152 2824 (SK_4_3_0.getD 2 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_0_2]
  decide +kernel
#print axioms foldK_4_3_2

theorem foldK_4_3_3 :
    CK_4_0_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 2 default))) =
    encS 152 2824 (SK_4_3_0.getD 3 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_0_3]
  decide +kernel
#print axioms foldK_4_3_3

theorem foldK_4_3_4 :
    CK_4_1_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 3 default))) =
    encS 152 2824 (SK_4_3_0.getD 4 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_1_0]
  decide +kernel
#print axioms foldK_4_3_4

theorem foldK_4_3_5 :
    CK_4_1_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 4 default))) =
    encS 152 2824 (SK_4_3_0.getD 5 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_1_1]
  decide +kernel
#print axioms foldK_4_3_5

end Uniform2754.ChainDetailed.Product.RankCert
