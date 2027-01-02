import Uniform2752FinalPProductC1cProto
import Uniform2752FinalPProductGBankQ10A
import Uniform2752FinalPProductGBankQ10B
import Uniform2752FinalPProductCell10_16Defs

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.GBankQ10Guard

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.GBankQ10
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

theorem gBankQ10_eq : gBankQ10 = buildGuardFeeBank 10 :=
  NatBank.eq_build_of_navOK (guardFeeLeaf 10) 7 5 32 gBankQ10 rfl (by decide +kernel)
    ⟨gSub_eq_0, gSub_eq_1, gSub_eq_2, gSub_eq_3, gSub_eq_4, gSub_eq_5, gSub_eq_6, gSub_eq_7,
     gSub_eq_8, gSub_eq_9, gSub_eq_10, gSub_eq_11, gSub_eq_12, gSub_eq_13, gSub_eq_14, gSub_eq_15,
     gSub_eq_16, gSub_eq_17, gSub_eq_18, gSub_eq_19, gSub_eq_20, gSub_eq_21, gSub_eq_22, gSub_eq_23,
     gSub_eq_24, gSub_eq_25, gSub_eq_26, gSub_eq_27, gSub_eq_28, gSub_eq_29, gSub_eq_30, gSub_eq_31,
     trivial⟩

private theorem guard_antitone_ok : checkGuardFeeAntitone 10 gBankQ10 = true := by
  decide +kernel

private abbrev kdLeaf : ℕ → ℕ × ℕ := kdGuardLeaf 10 9 stateByRank9 gBankQ10

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def kdGuardBank : PairBank := eval% buildKDGuardBank 10 9 stateByRank9 gBankQ10

private theorem kdGuardBank_eq : kdGuardBank = buildKDGuardBank 10 9 stateByRank9 gBankQ10 := pbEq16 kdLeaf kdGuardBank

private theorem kdGuard_top76_ok : checkKDGuardTop76 9 kdGuardBank = true := by
  decide +kernel

private abbrev b11Leaf : ℕ → ℕ × ℕ := guardFromKDLeaf 10 9 stateByRank9 kdGuardBank
private theorem bank11_eq_kd : Cell10_16.bank11_10_16 = buildGuardBankFromKD 10 9 stateByRank9 kdGuardBank := pbEq16 b11Leaf Cell10_16.bank11_10_16

theorem wf_ok_11 :
    checkRange 0 2002 (checkWellFormedAt 10 Cell10_16.stateBankCell 11 Cell10_16.bank11_10_16) = true :=
  (guardBank_wf76_and_ok rfl checkRankInv9_ok guard_antitone_ok
    kdGuardBank_eq kdGuard_top76_ok bank11_eq_kd).1

theorem guard_ok :
    checkRange 0 2002 (checkGuardAt 10 Cell10_16.stateBankCell gBankQ10 Cell10_16.bank11_10_16) = true :=
  (guardBank_wf76_and_ok rfl checkRankInv9_ok guard_antitone_ok
    kdGuardBank_eq kdGuard_top76_ok bank11_eq_kd).2

end Uniform2754.ChainDetailed.Product.GBankQ10Guard
