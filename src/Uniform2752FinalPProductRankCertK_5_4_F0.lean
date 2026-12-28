import Uniform2752FinalPProductRankCertK_5_4_D0
import Uniform2752FinalPProductRankCertKGroups5

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_5_4_r` for runs r = 0..5 of the packed
certificate for `checkShapeSlice 5 4 0 4`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem foldK_5_4_0 :
    CK_5_0_0.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((initK 5 4 0 4)) =
    encS 160 3048 (SK_5_4_0.getD 0 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_0_0]
  decide +kernel
#print axioms foldK_5_4_0

theorem foldK_5_4_1 :
    CK_5_0_1.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 0 default))) =
    encS 160 3048 (SK_5_4_0.getD 1 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_0_1]
  decide +kernel
#print axioms foldK_5_4_1

theorem foldK_5_4_2 :
    CK_5_1_0.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 1 default))) =
    encS 160 3048 (SK_5_4_0.getD 2 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_1_0]
  decide +kernel
#print axioms foldK_5_4_2

theorem foldK_5_4_3 :
    CK_5_1_1.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 2 default))) =
    encS 160 3048 (SK_5_4_0.getD 3 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_1_1]
  decide +kernel
#print axioms foldK_5_4_3

theorem foldK_5_4_4 :
    CK_5_1_2.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 3 default))) =
    encS 160 3048 (SK_5_4_0.getD 4 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_1_2]
  decide +kernel
#print axioms foldK_5_4_4

theorem foldK_5_4_5 :
    CK_5_2_0.foldl (stepK (Int.ofNat (2 ^ 160)) (Int.ofNat (2 ^ (16 * 160))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 5 4 0 4) ((encS 160 3048 (SK_5_4_0.getD 4 default))) =
    encS 160 3048 (SK_5_4_0.getD 5 default) := by
  rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide), cgK_5_2_0]
  decide +kernel
#print axioms foldK_5_4_5

end Uniform2754.ChainDetailed.Product.RankCert
