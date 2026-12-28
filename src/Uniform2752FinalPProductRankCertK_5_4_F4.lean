import Uniform2752FinalPProductRankCertK_5_4_D1
import Uniform2752FinalPProductRankCertKGroups5

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_5_4_r` for runs r = 24..29 of the packed
certificate for `checkShapeSlice 5 4 0 4`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_5_4_24 :
    CK_5_7_2.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 5 default))) =
    encS 160 3048 (SK_5_4_1.getD 6 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_7_2]
  decide +kernel
#print axioms foldK_5_4_24

theorem foldK_5_4_25 :
    CK_5_7_3.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 6 default))) =
    encS 160 3048 (SK_5_4_1.getD 7 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_7_3]
  decide +kernel
#print axioms foldK_5_4_25

theorem foldK_5_4_26 :
    CK_5_8_0.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 7 default))) =
    encS 160 3048 (SK_5_4_1.getD 8 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_8_0]
  decide +kernel
#print axioms foldK_5_4_26

theorem foldK_5_4_27 :
    CK_5_8_1.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 8 default))) =
    encS 160 3048 (SK_5_4_1.getD 9 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_8_1]
  decide +kernel
#print axioms foldK_5_4_27

theorem foldK_5_4_28 :
    CK_5_8_2.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 9 default))) =
    encS 160 3048 (SK_5_4_1.getD 10 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_8_2]
  decide +kernel
#print axioms foldK_5_4_28

theorem foldK_5_4_29 :
    CK_5_8_3.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_1.getD 10 default))) =
    encS 160 3048 (SK_5_4_1.getD 11 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_8_3]
  decide +kernel
#print axioms foldK_5_4_29

end Uniform2754.ChainDetailed.Product.RankCert
