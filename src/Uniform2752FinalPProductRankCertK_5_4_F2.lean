import Uniform2752FinalPProductRankCertK_5_4_D0
import Uniform2752FinalPProductRankCertKGroups5

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_5_4_r` for runs r = 12..17 of the packed
certificate for `checkShapeSlice 5 4 0 4`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_5_4_12 :
    CK_5_4_1.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 11 default))) =
    encS 160 3048 (SK_5_4_0.getD 12 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_4_1]
  decide +kernel
#print axioms foldK_5_4_12

theorem foldK_5_4_13 :
    CK_5_4_2.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 12 default))) =
    encS 160 3048 (SK_5_4_0.getD 13 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_4_2]
  decide +kernel
#print axioms foldK_5_4_13

theorem foldK_5_4_14 :
    CK_5_5_0.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 13 default))) =
    encS 160 3048 (SK_5_4_0.getD 14 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_5_0]
  decide +kernel
#print axioms foldK_5_4_14

theorem foldK_5_4_15 :
    CK_5_5_1.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 14 default))) =
    encS 160 3048 (SK_5_4_0.getD 15 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_5_1]
  decide +kernel
#print axioms foldK_5_4_15

theorem foldK_5_4_16 :
    CK_5_5_2.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 15 default))) =
    encS 160 3048 (SK_5_4_0.getD 16 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_5_2]
  decide +kernel
#print axioms foldK_5_4_16

theorem foldK_5_4_17 :
    CK_5_5_3.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 16 default))) =
    encS 160 3048 (SK_5_4_0.getD 17 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_5_3]
  decide +kernel
#print axioms foldK_5_4_17

end Uniform2754.ChainDetailed.Product.RankCert
