import Uniform2752FinalPProductRankCertK_4_3_D1
import Uniform2752FinalPProductRankCertKGroups4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_3_r` for runs r = 30..35 of the packed
certificate for `checkShapeSlice 4 3 0 5`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_4_3_30 :
    CK_4_6_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 11 default))) =
    encS 152 2824 (SK_4_3_1.getD 12 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_6_3]
  decide +kernel
#print axioms foldK_4_3_30

theorem foldK_4_3_31 :
    CK_4_6_4.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 12 default))) =
    encS 152 2824 (SK_4_3_1.getD 13 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_6_4]
  decide +kernel
#print axioms foldK_4_3_31

theorem foldK_4_3_32 :
    CK_4_7_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 13 default))) =
    encS 152 2824 (SK_4_3_1.getD 14 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_7_0]
  decide +kernel
#print axioms foldK_4_3_32

theorem foldK_4_3_33 :
    CK_4_7_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 14 default))) =
    encS 152 2824 (SK_4_3_1.getD 15 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_7_1]
  decide +kernel
#print axioms foldK_4_3_33

theorem foldK_4_3_34 :
    CK_4_7_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 15 default))) =
    encS 152 2824 (SK_4_3_1.getD 16 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_7_2]
  decide +kernel
#print axioms foldK_4_3_34

theorem foldK_4_3_35 :
    CK_4_7_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5) ((encS 152 2824 (SK_4_3_1.getD 16 default))) =
    encS 152 2824 (SK_4_3_1.getD 17 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide), cgK_4_7_3]
  decide +kernel
#print axioms foldK_4_3_35

end Uniform2754.ChainDetailed.Product.RankCert
