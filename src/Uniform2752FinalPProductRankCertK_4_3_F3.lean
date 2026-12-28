import Uniform2752FinalPProductRankCertK_4_3_D0
import Uniform2752FinalPProductRankCertK_4_3_D1
import Uniform2752FinalPProductRankCertKGroups4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_3_r` for runs r = 18..23 of the packed
certificate for `checkShapeSlice 4 3 0 5`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_4_3_18 :
    CK_4_4_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_0.getD 17 default))) =
    encS 152 2824 (SK_4_3_1.getD 0 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_4_1]
  decide +kernel
#print axioms foldK_4_3_18

theorem foldK_4_3_19 :
    CK_4_4_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 0 default))) =
    encS 152 2824 (SK_4_3_1.getD 1 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_4_2]
  decide +kernel
#print axioms foldK_4_3_19

theorem foldK_4_3_20 :
    CK_4_4_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 1 default))) =
    encS 152 2824 (SK_4_3_1.getD 2 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_4_3]
  decide +kernel
#print axioms foldK_4_3_20

theorem foldK_4_3_21 :
    CK_4_4_4.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 2 default))) =
    encS 152 2824 (SK_4_3_1.getD 3 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_4_4]
  decide +kernel
#print axioms foldK_4_3_21

theorem foldK_4_3_22 :
    CK_4_5_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 3 default))) =
    encS 152 2824 (SK_4_3_1.getD 4 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_5_0]
  decide +kernel
#print axioms foldK_4_3_22

theorem foldK_4_3_23 :
    CK_4_5_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 4 default))) =
    encS 152 2824 (SK_4_3_1.getD 5 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_5_1]
  decide +kernel
#print axioms foldK_4_3_23

end Uniform2754.ChainDetailed.Product.RankCert
