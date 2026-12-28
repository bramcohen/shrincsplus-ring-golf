import Uniform2752FinalPProductRankCertK_5_4_D0
import Uniform2752FinalPProductRankCertKGroups5

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_5_4_r` for runs r = 6..11 of the packed
certificate for `checkShapeSlice 5 4 0 4`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_5_4_6 :
    CK_5_2_1.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 5 default))) =
    encS 160 3048 (SK_5_4_0.getD 6 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_2_1]
  decide +kernel
#print axioms foldK_5_4_6

theorem foldK_5_4_7 :
    CK_5_2_2.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 6 default))) =
    encS 160 3048 (SK_5_4_0.getD 7 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_2_2]
  decide +kernel
#print axioms foldK_5_4_7

theorem foldK_5_4_8 :
    CK_5_3_0.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 7 default))) =
    encS 160 3048 (SK_5_4_0.getD 8 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_3_0]
  decide +kernel
#print axioms foldK_5_4_8

theorem foldK_5_4_9 :
    CK_5_3_1.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 8 default))) =
    encS 160 3048 (SK_5_4_0.getD 9 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_3_1]
  decide +kernel
#print axioms foldK_5_4_9

theorem foldK_5_4_10 :
    CK_5_3_2.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 9 default))) =
    encS 160 3048 (SK_5_4_0.getD 10 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_3_2]
  decide +kernel
#print axioms foldK_5_4_10

theorem foldK_5_4_11 :
    CK_5_4_0.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 10 default))) =
    encS 160 3048 (SK_5_4_0.getD 11 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_4_0]
  decide +kernel
#print axioms foldK_5_4_11

end Uniform2754.ChainDetailed.Product.RankCert
