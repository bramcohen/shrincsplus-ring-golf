import Uniform2752FinalPProductRankCertK_4_4_D0
import Uniform2752FinalPProductRankCertK_4_4_D1
import Uniform2752FinalPProductRankCertKGroups4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_4_r` for runs r = 18..23 of the packed
certificate for `checkShapeSlice 4 4 0 4`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_4_4_18 :
    CK_4_4_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_0.getD 17 default))) =
    encS 152 3048 (SK_4_4_1.getD 0 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_4_1]
  decide +kernel
#print axioms foldK_4_4_18

theorem foldK_4_4_19 :
    CK_4_4_2.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_1.getD 0 default))) =
    encS 152 3048 (SK_4_4_1.getD 1 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_4_2]
  decide +kernel
#print axioms foldK_4_4_19

theorem foldK_4_4_20 :
    CK_4_4_3.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_1.getD 1 default))) =
    encS 152 3048 (SK_4_4_1.getD 2 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_4_3]
  decide +kernel
#print axioms foldK_4_4_20

theorem foldK_4_4_21 :
    CK_4_4_4.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_1.getD 2 default))) =
    encS 152 3048 (SK_4_4_1.getD 3 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_4_4]
  decide +kernel
#print axioms foldK_4_4_21

theorem foldK_4_4_22 :
    CK_4_5_0.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_1.getD 3 default))) =
    encS 152 3048 (SK_4_4_1.getD 4 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_5_0]
  decide +kernel
#print axioms foldK_4_4_22

theorem foldK_4_4_23 :
    CK_4_5_1.foldl (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4) ((encS 152 3048 (SK_4_4_1.getD 4 default))) =
    encS 152 3048 (SK_4_4_1.getD 5 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide), cgK_4_5_1]
  decide +kernel
#print axioms foldK_4_4_23

end Uniform2754.ChainDetailed.Product.RankCert
