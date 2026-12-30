import ShrinkStepRange2752
import Uniform2752FinalPProductGBankQ12A
import Uniform2752FinalPProductGBankQ12B
import Uniform2752FinalPProductCell12_16Batch2752J0
import Uniform2752FinalPProductCell12_16Batch2752J1
import Uniform2752FinalPProductCell12_16Batch2752J2
import Uniform2752FinalPProductCell12_16Batch2752J3
import Uniform2752FinalPProductCell12_16Batch2752J4
import Uniform2752FinalPProductCell12_16Batch2752J5
import Uniform2752FinalPProductCell12_16Batch2752J6
import Uniform2752FinalPProductCell12_16Batch2752J7
import Uniform2752FinalPProductCell12_16Batch2752J8
import Uniform2752FinalPProductCell12_16Batch2752J9
import Uniform2752FinalPProductCell12_16Batch2752J10

/-! Compact joint certificates, ShrinkBatch2752.py. -/
namespace Uniform2754.ChainDetailed.Product.Cell12_16.BatchProbe
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.CellCommon.Sparse
open Uniform2754.ChainDetailed.Product.SharedEBank (sharedEBank)
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000

open Uniform2754.ChainDetailed.Product.GBankQ12

private theorem natBank_unfold5 (f : ℕ → ℕ) :
    NatBank.build f 12 0 1 = (.bit (.bit (.bit (.bit (.bit (NatBank.build f 7 0 32) (NatBank.build f 7 16 32)) (.bit (NatBank.build f 7 8 32) (NatBank.build f 7 24 32))) (.bit (.bit (NatBank.build f 7 4 32) (NatBank.build f 7 20 32)) (.bit (NatBank.build f 7 12 32) (NatBank.build f 7 28 32)))) (.bit (.bit (.bit (NatBank.build f 7 2 32) (NatBank.build f 7 18 32)) (.bit (NatBank.build f 7 10 32) (NatBank.build f 7 26 32))) (.bit (.bit (NatBank.build f 7 6 32) (NatBank.build f 7 22 32)) (.bit (NatBank.build f 7 14 32) (NatBank.build f 7 30 32))))) (.bit (.bit (.bit (.bit (NatBank.build f 7 1 32) (NatBank.build f 7 17 32)) (.bit (NatBank.build f 7 9 32) (NatBank.build f 7 25 32))) (.bit (.bit (NatBank.build f 7 5 32) (NatBank.build f 7 21 32)) (.bit (NatBank.build f 7 13 32) (NatBank.build f 7 29 32)))) (.bit (.bit (.bit (NatBank.build f 7 3 32) (NatBank.build f 7 19 32)) (.bit (NatBank.build f 7 11 32) (NatBank.build f 7 27 32))) (.bit (.bit (NatBank.build f 7 7 32) (NatBank.build f 7 23 32)) (.bit (NatBank.build f 7 15 32) (NatBank.build f 7 31 32)))))) := rfl

theorem gBankQ12_eq : gBankQ12 = buildGuardFeeBank 12 :=
  Eq.trans (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_0 gSub_eq_16) (natBank_bit_eq gSub_eq_8 gSub_eq_24)) (natBank_bit_eq (natBank_bit_eq gSub_eq_4 gSub_eq_20) (natBank_bit_eq gSub_eq_12 gSub_eq_28))) (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_2 gSub_eq_18) (natBank_bit_eq gSub_eq_10 gSub_eq_26)) (natBank_bit_eq (natBank_bit_eq gSub_eq_6 gSub_eq_22) (natBank_bit_eq gSub_eq_14 gSub_eq_30)))) (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_1 gSub_eq_17) (natBank_bit_eq gSub_eq_9 gSub_eq_25)) (natBank_bit_eq (natBank_bit_eq gSub_eq_5 gSub_eq_21) (natBank_bit_eq gSub_eq_13 gSub_eq_29))) (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_3 gSub_eq_19) (natBank_bit_eq gSub_eq_11 gSub_eq_27)) (natBank_bit_eq (natBank_bit_eq gSub_eq_7 gSub_eq_23) (natBank_bit_eq gSub_eq_15 gSub_eq_31))))) (natBank_unfold5 (guardFeeLeaf 12)).symm

private theorem radSub_eq_0 : radSub_0 = NatBank.build radLeaf12_16 8 0 16 := by decide +kernel
private theorem radSub_eq_1 : radSub_1 = NatBank.build radLeaf12_16 8 1 16 := by decide +kernel
private theorem radSub_eq_2 : radSub_2 = NatBank.build radLeaf12_16 8 2 16 := by decide +kernel
private theorem radSub_eq_3 : radSub_3 = NatBank.build radLeaf12_16 8 3 16 := by decide +kernel
private theorem radSub_eq_4 : radSub_4 = NatBank.build radLeaf12_16 8 4 16 := by decide +kernel
private theorem radSub_eq_5 : radSub_5 = NatBank.build radLeaf12_16 8 5 16 := by decide +kernel
private theorem radSub_eq_6 : radSub_6 = NatBank.build radLeaf12_16 8 6 16 := by decide +kernel
private theorem radSub_eq_7 : radSub_7 = NatBank.build radLeaf12_16 8 7 16 := by decide +kernel
private theorem radSub_eq_8 : radSub_8 = NatBank.build radLeaf12_16 8 8 16 := by decide +kernel
private theorem radSub_eq_9 : radSub_9 = NatBank.build radLeaf12_16 8 9 16 := by decide +kernel
private theorem radSub_eq_10 : radSub_10 = NatBank.build radLeaf12_16 8 10 16 := by decide +kernel
private theorem radSub_eq_11 : radSub_11 = NatBank.build radLeaf12_16 8 11 16 := by decide +kernel
private theorem radSub_eq_12 : radSub_12 = NatBank.build radLeaf12_16 8 12 16 := by decide +kernel
private theorem radSub_eq_13 : radSub_13 = NatBank.build radLeaf12_16 8 13 16 := by decide +kernel
private theorem radSub_eq_14 : radSub_14 = NatBank.build radLeaf12_16 8 14 16 := by decide +kernel
private theorem radSub_eq_15 : radSub_15 = NatBank.build radLeaf12_16 8 15 16 := by decide +kernel
private theorem natBank_unfold4 (f : ℕ → ℕ) :
    NatBank.build f 12 0 1 = (.bit (.bit (.bit (.bit (NatBank.build f 8 0 16) (NatBank.build f 8 8 16)) (.bit (NatBank.build f 8 4 16) (NatBank.build f 8 12 16))) (.bit (.bit (NatBank.build f 8 2 16) (NatBank.build f 8 10 16)) (.bit (NatBank.build f 8 6 16) (NatBank.build f 8 14 16)))) (.bit (.bit (.bit (NatBank.build f 8 1 16) (NatBank.build f 8 9 16)) (.bit (NatBank.build f 8 5 16) (NatBank.build f 8 13 16))) (.bit (.bit (NatBank.build f 8 3 16) (NatBank.build f 8 11 16)) (.bit (NatBank.build f 8 7 16) (NatBank.build f 8 15 16))))) := rfl

theorem radBank12_16_eq : radBank12_16 = buildRadBank12_16 :=
  Eq.trans (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq radSub_eq_0 radSub_eq_8) (natBank_bit_eq radSub_eq_4 radSub_eq_12)) (natBank_bit_eq (natBank_bit_eq radSub_eq_2 radSub_eq_10) (natBank_bit_eq radSub_eq_6 radSub_eq_14))) (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq radSub_eq_1 radSub_eq_9) (natBank_bit_eq radSub_eq_5 radSub_eq_13)) (natBank_bit_eq (natBank_bit_eq radSub_eq_3 radSub_eq_11) (natBank_bit_eq radSub_eq_7 radSub_eq_15)))) (natBank_unfold4 radLeaf12_16).symm


#print axioms natBank_unfold5
#print axioms gBankQ12_eq
#print axioms radSub_eq_0
#print axioms radSub_eq_1
#print axioms radSub_eq_2
#print axioms radSub_eq_3
#print axioms radSub_eq_4
#print axioms radSub_eq_5
#print axioms radSub_eq_6
#print axioms radSub_eq_7
#print axioms radSub_eq_8
#print axioms radSub_eq_9
#print axioms radSub_eq_10
#print axioms radSub_eq_11
#print axioms radSub_eq_12
#print axioms radSub_eq_13
#print axioms radSub_eq_14
#print axioms radSub_eq_15
#print axioms natBank_unfold4
#print axioms radBank12_16_eq
private theorem wf_ok_11 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 11 bank11_12_16) = true :=
  unpackRange 12 stateBankCell 11 bank11_12_16 2002 $ by
    refine by_slices 2002 100 (by decide) ?_
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel

theorem wf_ok_all (j : ℕ) (hj : j ≤ 11) :
    checkRange 0 2002 (checkWellFormedAt 12 stateBankCell j (bankAt12_16 j)) = true := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact valid0.1
  · exact valid1.1
  · exact valid2.1
  · exact valid3.1
  · exact valid4.1
  · exact valid5.1
  · exact valid6.1
  · exact valid7.1
  · exact valid8.1
  · exact valid9.1
  · exact valid10.1
  · exact wf_ok_11
  · omega


theorem guard_ok : checkRange 0 2002 (checkGuardAt 12 stateBankCell gBankQ12 bank11_12_16) = true :=
  GuardSchedule.guardsNine 12 stateBankCell gBankQ12 bank11_12_16 $ by
    refine by_slices 2002 32 (by decide) ?_
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel

#print axioms wf_ok_11
#print axioms wf_ok_all
#print axioms guard_ok
end Uniform2754.ChainDetailed.Product.Cell12_16.BatchProbe
