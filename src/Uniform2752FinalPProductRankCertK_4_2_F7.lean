import Uniform2752FinalPProductRankCertK_4_2_D2
import Uniform2752FinalPProductRankCertKGroups4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_2_r` for runs r = 42..45 of the packed
certificate for `checkShapeSlice 4 2 0 6`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_4_2_42 :
    CK_4_9_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6) ((encS 152 2592 (SK_4_2_2.getD 5 default))) =
    encS 152 2592 (SK_4_2_2.getD 6 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide), cgK_4_9_1]
  decide +kernel
#print axioms foldK_4_2_42

theorem foldK_4_2_43 :
    CK_4_9_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6) ((encS 152 2592 (SK_4_2_2.getD 6 default))) =
    encS 152 2592 (SK_4_2_2.getD 7 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide), cgK_4_9_2]
  decide +kernel
#print axioms foldK_4_2_43

theorem foldK_4_2_44 :
    CK_4_9_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6) ((encS 152 2592 (SK_4_2_2.getD 7 default))) =
    encS 152 2592 (SK_4_2_2.getD 8 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide), cgK_4_9_3]
  decide +kernel
#print axioms foldK_4_2_44

theorem foldK_4_2_45 :
    CK_4_9_4.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6) ((encS 152 2592 (SK_4_2_2.getD 8 default))) =
    encS 152 2592 (SK_4_2_2.getD 9 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide), cgK_4_9_4]
  decide +kernel
#print axioms foldK_4_2_45

end Uniform2754.ChainDetailed.Product.RankCert
