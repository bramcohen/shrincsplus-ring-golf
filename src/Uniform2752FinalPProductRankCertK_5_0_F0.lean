import Uniform2752FinalPProductRankCertK_5_0_D

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_5_0_r` for runs r = 0..7 of the packed
certificate for `checkShapeSlice 5 0 0 8`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
private abbrev St := stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2152)) (Int.ofNat (2 ^ (16 * 2152))) 5 0 0 8
private noncomputable abbrev E (i : Nat) := encS 144 2152 (SK_5_0.getD i default)

theorem foldK_5_0_0 :
    CK_5_1_1.foldl St
    (CK_5_1_0.foldl St
    (CK_5_0_1.foldl St
    (CK_5_0_0.foldl St ((initK 5 0 0 8))))) =
    E 0 := by
  decide +kernel

theorem foldK_5_0_1 :
    CK_5_2_2.foldl St
    (CK_5_2_1.foldl St
    (CK_5_2_0.foldl St
    (CK_5_1_2.foldl St ((E 0))))) =
    E 1 := by
  decide +kernel

theorem foldK_5_0_2 :
    CK_5_3_2.foldl St
    (CK_5_3_1.foldl St
    (CK_5_3_0.foldl St ((E 1)))) =
    E 2 := by
  decide +kernel

theorem foldK_5_0_3 :
    CK_5_4_2.foldl St
    (CK_5_4_1.foldl St
    (CK_5_4_0.foldl St ((E 2)))) =
    E 3 := by
  decide +kernel

theorem foldK_5_0_4 :
    CK_5_5_3.foldl St
    (CK_5_5_2.foldl St
    (CK_5_5_1.foldl St
    (CK_5_5_0.foldl St ((E 3))))) =
    E 4 := by
  decide +kernel

theorem foldK_5_0_5 :
    CK_5_6_3.foldl St
    (CK_5_6_2.foldl St
    (CK_5_6_1.foldl St
    (CK_5_6_0.foldl St ((E 4))))) =
    E 5 := by
  decide +kernel

theorem foldK_5_0_6 :
    CK_5_7_3.foldl St
    (CK_5_7_2.foldl St
    (CK_5_7_1.foldl St
    (CK_5_7_0.foldl St ((E 5))))) =
    E 6 := by
  decide +kernel

theorem foldK_5_0_7 :
    CK_5_8_3.foldl St
    (CK_5_8_2.foldl St
    (CK_5_8_1.foldl St
    (CK_5_8_0.foldl St ((E 6))))) =
    E 7 := by
  decide +kernel

end Uniform2754.ChainDetailed.Product.RankCert
