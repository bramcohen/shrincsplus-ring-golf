import Uniform2752FinalPProductRankCertK_4_0_D

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fold checks `foldK_4_0_r` for runs r = 0..11 of the packed
certificate for `checkShapeSlice 4 0 0 8`: folding `stepK` over the run's corner pieces from the
packed state before the run gives the packed state after it (`decide +kernel`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
private abbrev St := stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2144)) (Int.ofNat (2 ^ (16 * 2144))) 4 0 0 8
private noncomputable abbrev E (i : Nat) := encS 144 2144 (SK_4_0.getD i default)

theorem foldK_4_0_0 :
    CK_4_0_3.foldl St
    (CK_4_0_2.foldl St
    (CK_4_0_1.foldl St
    (CK_4_0_0.foldl St ((initK 4 0 0 8))))) =
    E 0 := by
  decide +kernel

theorem foldK_4_0_1 :
    CK_4_1_3.foldl St
    (CK_4_1_2.foldl St
    (CK_4_1_1.foldl St
    (CK_4_1_0.foldl St ((E 0))))) =
    E 1 := by
  decide +kernel

theorem foldK_4_0_2 :
    CK_4_2_2.foldl St
    (CK_4_2_1.foldl St
    (CK_4_2_0.foldl St ((E 1)))) =
    E 2 := by
  decide +kernel

theorem foldK_4_0_3 :
    CK_4_3_2.foldl St
    (CK_4_3_1.foldl St
    (CK_4_3_0.foldl St
    (CK_4_2_3.foldl St ((E 2))))) =
    E 3 := by
  decide +kernel

theorem foldK_4_0_4 :
    CK_4_4_1.foldl St
    (CK_4_4_0.foldl St
    (CK_4_3_4.foldl St
    (CK_4_3_3.foldl St ((E 3))))) =
    E 4 := by
  decide +kernel

theorem foldK_4_0_5 :
    CK_4_5_0.foldl St
    (CK_4_4_4.foldl St
    (CK_4_4_3.foldl St
    (CK_4_4_2.foldl St ((E 4))))) =
    E 5 := by
  decide +kernel

theorem foldK_4_0_6 :
    CK_4_5_4.foldl St
    (CK_4_5_3.foldl St
    (CK_4_5_2.foldl St
    (CK_4_5_1.foldl St ((E 5))))) =
    E 6 := by
  decide +kernel

theorem foldK_4_0_7 :
    CK_4_6_3.foldl St
    (CK_4_6_2.foldl St
    (CK_4_6_1.foldl St
    (CK_4_6_0.foldl St ((E 6))))) =
    E 7 := by
  decide +kernel

theorem foldK_4_0_8 :
    CK_4_7_2.foldl St
    (CK_4_7_1.foldl St
    (CK_4_7_0.foldl St
    (CK_4_6_4.foldl St ((E 7))))) =
    E 8 := by
  decide +kernel

theorem foldK_4_0_9 :
    CK_4_8_0.foldl St
    (CK_4_7_4.foldl St
    (CK_4_7_3.foldl St ((E 8)))) =
    E 9 := by
  decide +kernel

theorem foldK_4_0_10 :
    CK_4_8_3.foldl St
    (CK_4_8_2.foldl St
    (CK_4_8_1.foldl St ((E 9)))) =
    E 10 := by
  decide +kernel

theorem foldK_4_0_11 :
    CK_4_9_3.foldl St
    (CK_4_9_2.foldl St
    (CK_4_9_1.foldl St
    (CK_4_9_0.foldl St ((E 10))))) =
    E 11 := by
  decide +kernel

end Uniform2754.ChainDetailed.Product.RankCert
