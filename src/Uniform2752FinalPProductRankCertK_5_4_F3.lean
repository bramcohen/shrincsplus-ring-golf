import Uniform2752FinalPProductRankCertK_5_4_D0
import Uniform2752FinalPProductRankCertK_5_4_D1
import Uniform2752FinalPProductRankCertKGroups5

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_5_4_r` for runs r = 18..23 of the packed
certificate for `checkShapeSlice 5 4 0 4`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_5_4_18 :
    CK_5_6_0.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 17 default))) =
    encS 160 3048 (SK_5_4_1.getD 0 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_6_0]
  decide +kernel
#print axioms foldK_5_4_18

theorem foldK_5_4_19 :
    CK_5_6_1.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 0 default))) =
    encS 160 3048 (SK_5_4_1.getD 1 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_6_1]
  decide +kernel
#print axioms foldK_5_4_19

theorem foldK_5_4_20 :
    CK_5_6_2.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 1 default))) =
    encS 160 3048 (SK_5_4_1.getD 2 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_6_2]
  decide +kernel
#print axioms foldK_5_4_20

theorem foldK_5_4_21 :
    CK_5_6_3.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 2 default))) =
    encS 160 3048 (SK_5_4_1.getD 3 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_6_3]
  decide +kernel
#print axioms foldK_5_4_21

theorem foldK_5_4_22 :
    CK_5_7_0.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 3 default))) =
    encS 160 3048 (SK_5_4_1.getD 4 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_7_0]
  decide +kernel
#print axioms foldK_5_4_22

theorem foldK_5_4_23 :
    CK_5_7_1.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 4 default))) =
    encS 160 3048 (SK_5_4_1.getD 5 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_7_1]
  decide +kernel
#print axioms foldK_5_4_23

end Uniform2754.ChainDetailed.Product.RankCert
