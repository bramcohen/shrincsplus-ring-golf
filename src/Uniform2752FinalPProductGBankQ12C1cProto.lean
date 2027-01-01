import Uniform2752FinalPProductC1cProto
import Uniform2752FinalPProductGBankQ12A
import Uniform2752FinalPProductGBankQ12B
import Uniform2752FinalPProductCell12_16Defs
import Uniform2752FinalPProductCell12_32Defs

/-!
Statement and proofs; built by the lead before landing.

Statement first. Linux VM benchmark prototype for `ProductRedesign2752` (`C1c.1` + `C1a` at
load `q = 12`), proving `gBankQ12_eq`, `wf_ok_11`, and `guard_ok` simultaneously for **both**
`Cell12_16` and `Cell12_32` via a single `(k, x+y, h, w)` guard bank (`714` `arrivals` calls vs.
`2 × 2,001 × 49 = 196,098` baseline calls — a `274.6×` reduction).
Namespace `Uniform2754.ChainDetailed.Product.GBankQ12C1cProto`.
Status of pieces: all theorems in this module are status (a) kernel checks (zero open inputs).
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.GBankQ12C1cProto

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.GBankQ12
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

theorem gBankQ12_eq : gBankQ12 = buildGuardFeeBank 12 :=
  NatBank.eq_build_of_navOK (guardFeeLeaf 12) 7 5 32 gBankQ12 rfl (by decide +kernel)
    ⟨gSub_eq_0, gSub_eq_1, gSub_eq_2, gSub_eq_3, gSub_eq_4, gSub_eq_5, gSub_eq_6, gSub_eq_7,
     gSub_eq_8, gSub_eq_9, gSub_eq_10, gSub_eq_11, gSub_eq_12, gSub_eq_13, gSub_eq_14, gSub_eq_15,
     gSub_eq_16, gSub_eq_17, gSub_eq_18, gSub_eq_19, gSub_eq_20, gSub_eq_21, gSub_eq_22, gSub_eq_23,
     gSub_eq_24, gSub_eq_25, gSub_eq_26, gSub_eq_27, gSub_eq_28, gSub_eq_29, gSub_eq_30, gSub_eq_31,
     trivial⟩

private theorem guard_antitone_12_ok : checkGuardFeeAntitone 12 gBankQ12 = true := by
  decide +kernel

private abbrev kdLeaf12 : ℕ → ℕ × ℕ := kdGuardLeaf 12 9 stateByRank9 gBankQ12

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def kdGuardBank12 : PairBank := eval% buildKDGuardBank 12 9 stateByRank9 gBankQ12

private abbrev kdN (i : ℕ) : PairBank := kdGuardBank12.nav 4 i
private abbrev kdE (i : ℕ) : PairBank := PairBank.build kdLeaf12 7 i 16

private theorem kdSub_0 : kdN 0 = kdE 0 := by decide +kernel
private theorem kdSub_1 : kdN 1 = kdE 1 := by decide +kernel
private theorem kdSub_2 : kdN 2 = kdE 2 := by decide +kernel
private theorem kdSub_3 : kdN 3 = kdE 3 := by decide +kernel
private theorem kdSub_4 : kdN 4 = kdE 4 := by decide +kernel
private theorem kdSub_5 : kdN 5 = kdE 5 := by decide +kernel
private theorem kdSub_6 : kdN 6 = kdE 6 := by decide +kernel
private theorem kdSub_7 : kdN 7 = kdE 7 := by decide +kernel
private theorem kdSub_8 : kdN 8 = kdE 8 := by decide +kernel
private theorem kdSub_9 : kdN 9 = kdE 9 := by decide +kernel
private theorem kdSub_10 : kdN 10 = kdE 10 := by decide +kernel
private theorem kdSub_11 : kdN 11 = kdE 11 := by decide +kernel
private theorem kdSub_12 : kdN 12 = kdE 12 := by decide +kernel
private theorem kdSub_13 : kdN 13 = kdE 13 := by decide +kernel
private theorem kdSub_14 : kdN 14 = kdE 14 := by decide +kernel
private theorem kdSub_15 : kdN 15 = kdE 15 := by decide +kernel

private theorem kdGuardBank12_eq :
    kdGuardBank12 = buildKDGuardBank 12 9 stateByRank9 gBankQ12 :=
  PairBank.eq_build_of_navOK kdLeaf12 7 4 16 kdGuardBank12 rfl (by decide +kernel)
    ⟨kdSub_0, kdSub_1, kdSub_2, kdSub_3, kdSub_4, kdSub_5, kdSub_6, kdSub_7,
     kdSub_8, kdSub_9, kdSub_10, kdSub_11, kdSub_12, kdSub_13, kdSub_14, kdSub_15, trivial⟩

private theorem kdGuard12_top76_ok : checkKDGuardTop76 9 kdGuardBank12 = true := by
  decide +kernel

private abbrev b11Leaf12 : ℕ → ℕ × ℕ := guardFromKDLeaf 12 9 stateByRank9 kdGuardBank12
private abbrev b11N (i : ℕ) : PairBank := Cell12_16.bank11_12_16.nav 4 i
private abbrev b11E (i : ℕ) : PairBank := PairBank.build b11Leaf12 7 i 16

private theorem b11Sub_0 : b11N 0 = b11E 0 := by decide +kernel
private theorem b11Sub_1 : b11N 1 = b11E 1 := by decide +kernel
private theorem b11Sub_2 : b11N 2 = b11E 2 := by decide +kernel
private theorem b11Sub_3 : b11N 3 = b11E 3 := by decide +kernel
private theorem b11Sub_4 : b11N 4 = b11E 4 := by decide +kernel
private theorem b11Sub_5 : b11N 5 = b11E 5 := by decide +kernel
private theorem b11Sub_6 : b11N 6 = b11E 6 := by decide +kernel
private theorem b11Sub_7 : b11N 7 = b11E 7 := by decide +kernel
private theorem b11Sub_8 : b11N 8 = b11E 8 := by decide +kernel
private theorem b11Sub_9 : b11N 9 = b11E 9 := by decide +kernel
private theorem b11Sub_10 : b11N 10 = b11E 10 := by decide +kernel
private theorem b11Sub_11 : b11N 11 = b11E 11 := by decide +kernel
private theorem b11Sub_12 : b11N 12 = b11E 12 := by decide +kernel
private theorem b11Sub_13 : b11N 13 = b11E 13 := by decide +kernel
private theorem b11Sub_14 : b11N 14 = b11E 14 := by decide +kernel
private theorem b11Sub_15 : b11N 15 = b11E 15 := by decide +kernel

private theorem bank11_12_16_eq_kd :
    Cell12_16.bank11_12_16 = buildGuardBankFromKD 12 9 stateByRank9 kdGuardBank12 :=
  PairBank.eq_build_of_navOK b11Leaf12 7 4 16 Cell12_16.bank11_12_16 rfl (by decide +kernel)
    ⟨b11Sub_0, b11Sub_1, b11Sub_2, b11Sub_3, b11Sub_4, b11Sub_5, b11Sub_6, b11Sub_7,
     b11Sub_8, b11Sub_9, b11Sub_10, b11Sub_11, b11Sub_12, b11Sub_13, b11Sub_14, b11Sub_15,
     trivial⟩

private theorem bank11_12_32_eq_16 : Cell12_32.bank11_12_32 = Cell12_16.bank11_12_16 := by
  decide +kernel

theorem wf_ok_11_12_16 :
    checkRange 0 2002 (checkWellFormedAt 12 Cell12_16.stateBankCell 11 Cell12_16.bank11_12_16) = true :=
  (guardBank_wf76_and_ok rfl checkRankInv9_ok guard_antitone_12_ok
    kdGuardBank12_eq kdGuard12_top76_ok bank11_12_16_eq_kd).1

theorem guard_ok_12_16 :
    checkRange 0 2002 (checkGuardAt 12 Cell12_16.stateBankCell gBankQ12 Cell12_16.bank11_12_16) = true :=
  (guardBank_wf76_and_ok rfl checkRankInv9_ok guard_antitone_12_ok
    kdGuardBank12_eq kdGuard12_top76_ok bank11_12_16_eq_kd).2

theorem wf_ok_11_12_32 :
    checkRange 0 2002 (checkWellFormedAt 12 Cell12_32.stateBankCell 11 Cell12_32.bank11_12_32) = true := by
  rw [bank11_12_32_eq_16]; exact wf_ok_11_12_16

theorem guard_ok_12_32 :
    checkRange 0 2002 (checkGuardAt 12 Cell12_32.stateBankCell gBankQ12 Cell12_32.bank11_12_32) = true := by
  rw [bank11_12_32_eq_16]; exact guard_ok_12_16

#print axioms gBankQ12_eq
#print axioms wf_ok_11_12_16
#print axioms guard_ok_12_16
#print axioms wf_ok_11_12_32
#print axioms guard_ok_12_32

end Uniform2754.ChainDetailed.Product.GBankQ12C1cProto
