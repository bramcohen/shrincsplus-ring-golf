import Uniform2752FinalPProductRankCertK_0_0_D

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_0_0_r` for runs r = 0..8 of the packed
certificate for `checkShapeSlice 0 0 0 8`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
private abbrev St := stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 1816)) (Int.ofNat (2 ^ (16 * 1816))) 0 0 0 8
private noncomputable abbrev E (i : Nat) := encS 120 1816 (SK_0_0.getD i default)

theorem foldK_0_0_0 :
    CK_0_0_0.foldl St ((initK 0 0 0 8)) =
    E 0 := by
  decide +kernel

theorem foldK_0_0_1 :
    CK_0_1_0.foldl St ((E 0)) =
    E 1 := by
  decide +kernel

theorem foldK_0_0_2 :
    CK_0_2_0.foldl St ((E 1)) =
    E 2 := by
  decide +kernel

theorem foldK_0_0_3 :
    CK_0_3_0.foldl St ((E 2)) =
    E 3 := by
  decide +kernel

theorem foldK_0_0_4 :
    CK_0_4_0.foldl St ((E 3)) =
    E 4 := by
  decide +kernel

theorem foldK_0_0_5 :
    CK_0_5_0.foldl St ((E 4)) =
    E 5 := by
  decide +kernel

theorem foldK_0_0_6 :
    CK_0_6_0.foldl St ((E 5)) =
    E 6 := by
  decide +kernel

theorem foldK_0_0_7 :
    CK_0_7_0.foldl St ((E 6)) =
    E 7 := by
  decide +kernel

theorem foldK_0_0_8 :
    CK_0_8_0.foldl St ((E 7)) =
    E 8 := by
  decide +kernel

end Uniform2754.ChainDetailed.Product.RankCert
