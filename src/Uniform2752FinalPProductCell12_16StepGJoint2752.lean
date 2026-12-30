import Uniform2752FinalPProductCell12_16StepB2Joint2752
import ShrinkStepRange2752
import Uniform2752FinalPProductCell12_16Defs
import Uniform2752FinalPProductGBankQ12A
import Uniform2752FinalPProductGBankQ12B
import Uniform2752FinalPProductCellCompact

/-! Shrink2752.md, Fuse packed comparisons and current well-formedness. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell12_16.JointProbe

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ12
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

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

private abbrev PW0 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 0 bank0_12_16)
private abbrev SW0 (a b : ℕ) : Prop := checkRange a b PW0 = true
private theorem sW0_0 : SW0 0 100 := by decide +kernel
private theorem sW0_1 : SW0 100 200 := by decide +kernel
private theorem sW0_2 : SW0 200 300 := by decide +kernel
private theorem sW0_3 : SW0 300 400 := by decide +kernel
private theorem sW0_4 : SW0 400 500 := by decide +kernel
private theorem sW0_5 : SW0 500 600 := by decide +kernel
private theorem sW0_6 : SW0 600 700 := by decide +kernel
private theorem sW0_7 : SW0 700 800 := by decide +kernel
private theorem sW0_8 : SW0 800 900 := by decide +kernel
private theorem sW0_9 : SW0 900 1000 := by decide +kernel
private theorem sW0_10 : SW0 1000 1100 := by decide +kernel
private theorem sW0_11 : SW0 1100 1200 := by decide +kernel
private theorem sW0_12 : SW0 1200 1300 := by decide +kernel
private theorem sW0_13 : SW0 1300 1400 := by decide +kernel
private theorem sW0_14 : SW0 1400 1500 := by decide +kernel
private theorem sW0_15 : SW0 1500 1600 := by decide +kernel
private theorem sW0_16 : SW0 1600 1700 := by decide +kernel
private theorem sW0_17 : SW0 1700 1800 := by decide +kernel
private theorem sW0_18 : SW0 1800 1900 := by decide +kernel
private theorem sW0_19 : SW0 1900 2000 := by decide +kernel
private theorem sW0_20 : SW0 2000 2002 := by decide +kernel
private theorem wf_ok_0 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 0 bank0_12_16) = true :=
  unpackRange 12 stateBankCell 0 bank0_12_16 2002 $
  checkRange_of_cuts (p := PW0) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW0_0, sW0_1, sW0_2, sW0_3, sW0_4, sW0_5, sW0_6, sW0_7, sW0_8, sW0_9, sW0_10, sW0_11, sW0_12, sW0_13, sW0_14, sW0_15, sW0_16, sW0_17, sW0_18, sW0_19, sW0_20, trivial⟩
private abbrev PW1 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 1 bank1_12_16)
private abbrev SW1 (a b : ℕ) : Prop := checkRange a b PW1 = true
private theorem sW1_0 : SW1 0 100 := by decide +kernel
private theorem sW1_1 : SW1 100 200 := by decide +kernel
private theorem sW1_2 : SW1 200 300 := by decide +kernel
private theorem sW1_3 : SW1 300 400 := by decide +kernel
private theorem sW1_4 : SW1 400 500 := by decide +kernel
private theorem sW1_5 : SW1 500 600 := by decide +kernel
private theorem sW1_6 : SW1 600 700 := by decide +kernel
private theorem sW1_7 : SW1 700 800 := by decide +kernel
private theorem sW1_8 : SW1 800 900 := by decide +kernel
private theorem sW1_9 : SW1 900 1000 := by decide +kernel
private theorem sW1_10 : SW1 1000 1100 := by decide +kernel
private theorem sW1_11 : SW1 1100 1200 := by decide +kernel
private theorem sW1_12 : SW1 1200 1300 := by decide +kernel
private theorem sW1_13 : SW1 1300 1400 := by decide +kernel
private theorem sW1_14 : SW1 1400 1500 := by decide +kernel
private theorem sW1_15 : SW1 1500 1600 := by decide +kernel
private theorem sW1_16 : SW1 1600 1700 := by decide +kernel
private theorem sW1_17 : SW1 1700 1800 := by decide +kernel
private theorem sW1_18 : SW1 1800 1900 := by decide +kernel
private theorem sW1_19 : SW1 1900 2000 := by decide +kernel
private theorem sW1_20 : SW1 2000 2002 := by decide +kernel
private theorem wf_ok_1 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 1 bank1_12_16) = true :=
  unpackRange 12 stateBankCell 1 bank1_12_16 2002 $
  checkRange_of_cuts (p := PW1) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW1_0, sW1_1, sW1_2, sW1_3, sW1_4, sW1_5, sW1_6, sW1_7, sW1_8, sW1_9, sW1_10, sW1_11, sW1_12, sW1_13, sW1_14, sW1_15, sW1_16, sW1_17, sW1_18, sW1_19, sW1_20, trivial⟩
private abbrev PW2 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 2 bank2_12_16)
private abbrev SW2 (a b : ℕ) : Prop := checkRange a b PW2 = true
private theorem sW2_0 : SW2 0 100 := by decide +kernel
private theorem sW2_1 : SW2 100 200 := by decide +kernel
private theorem sW2_2 : SW2 200 300 := by decide +kernel
private theorem sW2_3 : SW2 300 400 := by decide +kernel
private theorem sW2_4 : SW2 400 500 := by decide +kernel
private theorem sW2_5 : SW2 500 600 := by decide +kernel
private theorem sW2_6 : SW2 600 700 := by decide +kernel
private theorem sW2_7 : SW2 700 800 := by decide +kernel
private theorem sW2_8 : SW2 800 900 := by decide +kernel
private theorem sW2_9 : SW2 900 1000 := by decide +kernel
private theorem sW2_10 : SW2 1000 1100 := by decide +kernel
private theorem sW2_11 : SW2 1100 1200 := by decide +kernel
private theorem sW2_12 : SW2 1200 1300 := by decide +kernel
private theorem sW2_13 : SW2 1300 1400 := by decide +kernel
private theorem sW2_14 : SW2 1400 1500 := by decide +kernel
private theorem sW2_15 : SW2 1500 1600 := by decide +kernel
private theorem sW2_16 : SW2 1600 1700 := by decide +kernel
private theorem sW2_17 : SW2 1700 1800 := by decide +kernel
private theorem sW2_18 : SW2 1800 1900 := by decide +kernel
private theorem sW2_19 : SW2 1900 2000 := by decide +kernel
private theorem sW2_20 : SW2 2000 2002 := by decide +kernel
private theorem wf_ok_2 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 2 bank2_12_16) = true :=
  unpackRange 12 stateBankCell 2 bank2_12_16 2002 $
  checkRange_of_cuts (p := PW2) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW2_0, sW2_1, sW2_2, sW2_3, sW2_4, sW2_5, sW2_6, sW2_7, sW2_8, sW2_9, sW2_10, sW2_11, sW2_12, sW2_13, sW2_14, sW2_15, sW2_16, sW2_17, sW2_18, sW2_19, sW2_20, trivial⟩
private abbrev PW5 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 5 bank5_12_16)
private abbrev SW5 (a b : ℕ) : Prop := checkRange a b PW5 = true
private theorem sW5_0 : SW5 0 100 := by decide +kernel
private theorem sW5_1 : SW5 100 200 := by decide +kernel
private theorem sW5_2 : SW5 200 300 := by decide +kernel
private theorem sW5_3 : SW5 300 400 := by decide +kernel
private theorem sW5_4 : SW5 400 500 := by decide +kernel
private theorem sW5_5 : SW5 500 600 := by decide +kernel
private theorem sW5_6 : SW5 600 700 := by decide +kernel
private theorem sW5_7 : SW5 700 800 := by decide +kernel
private theorem sW5_8 : SW5 800 900 := by decide +kernel
private theorem sW5_9 : SW5 900 1000 := by decide +kernel
private theorem sW5_10 : SW5 1000 1100 := by decide +kernel
private theorem sW5_11 : SW5 1100 1200 := by decide +kernel
private theorem sW5_12 : SW5 1200 1300 := by decide +kernel
private theorem sW5_13 : SW5 1300 1400 := by decide +kernel
private theorem sW5_14 : SW5 1400 1500 := by decide +kernel
private theorem sW5_15 : SW5 1500 1600 := by decide +kernel
private theorem sW5_16 : SW5 1600 1700 := by decide +kernel
private theorem sW5_17 : SW5 1700 1800 := by decide +kernel
private theorem sW5_18 : SW5 1800 1900 := by decide +kernel
private theorem sW5_19 : SW5 1900 2000 := by decide +kernel
private theorem sW5_20 : SW5 2000 2002 := by decide +kernel
private theorem wf_ok_5 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 5 bank5_12_16) = true :=
  unpackRange 12 stateBankCell 5 bank5_12_16 2002 $
  checkRange_of_cuts (p := PW5) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW5_0, sW5_1, sW5_2, sW5_3, sW5_4, sW5_5, sW5_6, sW5_7, sW5_8, sW5_9, sW5_10, sW5_11, sW5_12, sW5_13, sW5_14, sW5_15, sW5_16, sW5_17, sW5_18, sW5_19, sW5_20, trivial⟩
private abbrev PW6 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 6 bank6_12_16)
private abbrev SW6 (a b : ℕ) : Prop := checkRange a b PW6 = true
private theorem sW6_0 : SW6 0 100 := by decide +kernel
private theorem sW6_1 : SW6 100 200 := by decide +kernel
private theorem sW6_2 : SW6 200 300 := by decide +kernel
private theorem sW6_3 : SW6 300 400 := by decide +kernel
private theorem sW6_4 : SW6 400 500 := by decide +kernel
private theorem sW6_5 : SW6 500 600 := by decide +kernel
private theorem sW6_6 : SW6 600 700 := by decide +kernel
private theorem sW6_7 : SW6 700 800 := by decide +kernel
private theorem sW6_8 : SW6 800 900 := by decide +kernel
private theorem sW6_9 : SW6 900 1000 := by decide +kernel
private theorem sW6_10 : SW6 1000 1100 := by decide +kernel
private theorem sW6_11 : SW6 1100 1200 := by decide +kernel
private theorem sW6_12 : SW6 1200 1300 := by decide +kernel
private theorem sW6_13 : SW6 1300 1400 := by decide +kernel
private theorem sW6_14 : SW6 1400 1500 := by decide +kernel
private theorem sW6_15 : SW6 1500 1600 := by decide +kernel
private theorem sW6_16 : SW6 1600 1700 := by decide +kernel
private theorem sW6_17 : SW6 1700 1800 := by decide +kernel
private theorem sW6_18 : SW6 1800 1900 := by decide +kernel
private theorem sW6_19 : SW6 1900 2000 := by decide +kernel
private theorem sW6_20 : SW6 2000 2002 := by decide +kernel
private theorem wf_ok_6 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 6 bank6_12_16) = true :=
  unpackRange 12 stateBankCell 6 bank6_12_16 2002 $
  checkRange_of_cuts (p := PW6) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW6_0, sW6_1, sW6_2, sW6_3, sW6_4, sW6_5, sW6_6, sW6_7, sW6_8, sW6_9, sW6_10, sW6_11, sW6_12, sW6_13, sW6_14, sW6_15, sW6_16, sW6_17, sW6_18, sW6_19, sW6_20, trivial⟩
private abbrev PW7 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 7 bank7_12_16)
private abbrev SW7 (a b : ℕ) : Prop := checkRange a b PW7 = true
private theorem sW7_0 : SW7 0 100 := by decide +kernel
private theorem sW7_1 : SW7 100 200 := by decide +kernel
private theorem sW7_2 : SW7 200 300 := by decide +kernel
private theorem sW7_3 : SW7 300 400 := by decide +kernel
private theorem sW7_4 : SW7 400 500 := by decide +kernel
private theorem sW7_5 : SW7 500 600 := by decide +kernel
private theorem sW7_6 : SW7 600 700 := by decide +kernel
private theorem sW7_7 : SW7 700 800 := by decide +kernel
private theorem sW7_8 : SW7 800 900 := by decide +kernel
private theorem sW7_9 : SW7 900 1000 := by decide +kernel
private theorem sW7_10 : SW7 1000 1100 := by decide +kernel
private theorem sW7_11 : SW7 1100 1200 := by decide +kernel
private theorem sW7_12 : SW7 1200 1300 := by decide +kernel
private theorem sW7_13 : SW7 1300 1400 := by decide +kernel
private theorem sW7_14 : SW7 1400 1500 := by decide +kernel
private theorem sW7_15 : SW7 1500 1600 := by decide +kernel
private theorem sW7_16 : SW7 1600 1700 := by decide +kernel
private theorem sW7_17 : SW7 1700 1800 := by decide +kernel
private theorem sW7_18 : SW7 1800 1900 := by decide +kernel
private theorem sW7_19 : SW7 1900 2000 := by decide +kernel
private theorem sW7_20 : SW7 2000 2002 := by decide +kernel
private theorem wf_ok_7 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 7 bank7_12_16) = true :=
  unpackRange 12 stateBankCell 7 bank7_12_16 2002 $
  checkRange_of_cuts (p := PW7) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW7_0, sW7_1, sW7_2, sW7_3, sW7_4, sW7_5, sW7_6, sW7_7, sW7_8, sW7_9, sW7_10, sW7_11, sW7_12, sW7_13, sW7_14, sW7_15, sW7_16, sW7_17, sW7_18, sW7_19, sW7_20, trivial⟩
private abbrev PW8 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 8 bank8_12_16)
private abbrev SW8 (a b : ℕ) : Prop := checkRange a b PW8 = true
private theorem sW8_0 : SW8 0 100 := by decide +kernel
private theorem sW8_1 : SW8 100 200 := by decide +kernel
private theorem sW8_2 : SW8 200 300 := by decide +kernel
private theorem sW8_3 : SW8 300 400 := by decide +kernel
private theorem sW8_4 : SW8 400 500 := by decide +kernel
private theorem sW8_5 : SW8 500 600 := by decide +kernel
private theorem sW8_6 : SW8 600 700 := by decide +kernel
private theorem sW8_7 : SW8 700 800 := by decide +kernel
private theorem sW8_8 : SW8 800 900 := by decide +kernel
private theorem sW8_9 : SW8 900 1000 := by decide +kernel
private theorem sW8_10 : SW8 1000 1100 := by decide +kernel
private theorem sW8_11 : SW8 1100 1200 := by decide +kernel
private theorem sW8_12 : SW8 1200 1300 := by decide +kernel
private theorem sW8_13 : SW8 1300 1400 := by decide +kernel
private theorem sW8_14 : SW8 1400 1500 := by decide +kernel
private theorem sW8_15 : SW8 1500 1600 := by decide +kernel
private theorem sW8_16 : SW8 1600 1700 := by decide +kernel
private theorem sW8_17 : SW8 1700 1800 := by decide +kernel
private theorem sW8_18 : SW8 1800 1900 := by decide +kernel
private theorem sW8_19 : SW8 1900 2000 := by decide +kernel
private theorem sW8_20 : SW8 2000 2002 := by decide +kernel
private theorem wf_ok_8 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 8 bank8_12_16) = true :=
  unpackRange 12 stateBankCell 8 bank8_12_16 2002 $
  checkRange_of_cuts (p := PW8) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW8_0, sW8_1, sW8_2, sW8_3, sW8_4, sW8_5, sW8_6, sW8_7, sW8_8, sW8_9, sW8_10, sW8_11, sW8_12, sW8_13, sW8_14, sW8_15, sW8_16, sW8_17, sW8_18, sW8_19, sW8_20, trivial⟩
private abbrev PW9 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 9 bank9_12_16)
private abbrev SW9 (a b : ℕ) : Prop := checkRange a b PW9 = true
private theorem sW9_0 : SW9 0 100 := by decide +kernel
private theorem sW9_1 : SW9 100 200 := by decide +kernel
private theorem sW9_2 : SW9 200 300 := by decide +kernel
private theorem sW9_3 : SW9 300 400 := by decide +kernel
private theorem sW9_4 : SW9 400 500 := by decide +kernel
private theorem sW9_5 : SW9 500 600 := by decide +kernel
private theorem sW9_6 : SW9 600 700 := by decide +kernel
private theorem sW9_7 : SW9 700 800 := by decide +kernel
private theorem sW9_8 : SW9 800 900 := by decide +kernel
private theorem sW9_9 : SW9 900 1000 := by decide +kernel
private theorem sW9_10 : SW9 1000 1100 := by decide +kernel
private theorem sW9_11 : SW9 1100 1200 := by decide +kernel
private theorem sW9_12 : SW9 1200 1300 := by decide +kernel
private theorem sW9_13 : SW9 1300 1400 := by decide +kernel
private theorem sW9_14 : SW9 1400 1500 := by decide +kernel
private theorem sW9_15 : SW9 1500 1600 := by decide +kernel
private theorem sW9_16 : SW9 1600 1700 := by decide +kernel
private theorem sW9_17 : SW9 1700 1800 := by decide +kernel
private theorem sW9_18 : SW9 1800 1900 := by decide +kernel
private theorem sW9_19 : SW9 1900 2000 := by decide +kernel
private theorem sW9_20 : SW9 2000 2002 := by decide +kernel
private theorem wf_ok_9 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 9 bank9_12_16) = true :=
  unpackRange 12 stateBankCell 9 bank9_12_16 2002 $
  checkRange_of_cuts (p := PW9) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW9_0, sW9_1, sW9_2, sW9_3, sW9_4, sW9_5, sW9_6, sW9_7, sW9_8, sW9_9, sW9_10, sW9_11, sW9_12, sW9_13, sW9_14, sW9_15, sW9_16, sW9_17, sW9_18, sW9_19, sW9_20, trivial⟩
private abbrev PW10 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 10 bank10_12_16)
private abbrev SW10 (a b : ℕ) : Prop := checkRange a b PW10 = true
private theorem sW10_0 : SW10 0 100 := by decide +kernel
private theorem sW10_1 : SW10 100 200 := by decide +kernel
private theorem sW10_2 : SW10 200 300 := by decide +kernel
private theorem sW10_3 : SW10 300 400 := by decide +kernel
private theorem sW10_4 : SW10 400 500 := by decide +kernel
private theorem sW10_5 : SW10 500 600 := by decide +kernel
private theorem sW10_6 : SW10 600 700 := by decide +kernel
private theorem sW10_7 : SW10 700 800 := by decide +kernel
private theorem sW10_8 : SW10 800 900 := by decide +kernel
private theorem sW10_9 : SW10 900 1000 := by decide +kernel
private theorem sW10_10 : SW10 1000 1100 := by decide +kernel
private theorem sW10_11 : SW10 1100 1200 := by decide +kernel
private theorem sW10_12 : SW10 1200 1300 := by decide +kernel
private theorem sW10_13 : SW10 1300 1400 := by decide +kernel
private theorem sW10_14 : SW10 1400 1500 := by decide +kernel
private theorem sW10_15 : SW10 1500 1600 := by decide +kernel
private theorem sW10_16 : SW10 1600 1700 := by decide +kernel
private theorem sW10_17 : SW10 1700 1800 := by decide +kernel
private theorem sW10_18 : SW10 1800 1900 := by decide +kernel
private theorem sW10_19 : SW10 1900 2000 := by decide +kernel
private theorem sW10_20 : SW10 2000 2002 := by decide +kernel
private theorem wf_ok_10 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 10 bank10_12_16) = true :=
  unpackRange 12 stateBankCell 10 bank10_12_16 2002 $
  checkRange_of_cuts (p := PW10) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW10_0, sW10_1, sW10_2, sW10_3, sW10_4, sW10_5, sW10_6, sW10_7, sW10_8, sW10_9, sW10_10, sW10_11, sW10_12, sW10_13, sW10_14, sW10_15, sW10_16, sW10_17, sW10_18, sW10_19, sW10_20, trivial⟩
private abbrev PW11 : ℕ → Bool := (quickWellFormedAt 12 stateBankCell 11 bank11_12_16)
private abbrev SW11 (a b : ℕ) : Prop := checkRange a b PW11 = true
private theorem sW11_0 : SW11 0 100 := by decide +kernel
private theorem sW11_1 : SW11 100 200 := by decide +kernel
private theorem sW11_2 : SW11 200 300 := by decide +kernel
private theorem sW11_3 : SW11 300 400 := by decide +kernel
private theorem sW11_4 : SW11 400 500 := by decide +kernel
private theorem sW11_5 : SW11 500 600 := by decide +kernel
private theorem sW11_6 : SW11 600 700 := by decide +kernel
private theorem sW11_7 : SW11 700 800 := by decide +kernel
private theorem sW11_8 : SW11 800 900 := by decide +kernel
private theorem sW11_9 : SW11 900 1000 := by decide +kernel
private theorem sW11_10 : SW11 1000 1100 := by decide +kernel
private theorem sW11_11 : SW11 1100 1200 := by decide +kernel
private theorem sW11_12 : SW11 1200 1300 := by decide +kernel
private theorem sW11_13 : SW11 1300 1400 := by decide +kernel
private theorem sW11_14 : SW11 1400 1500 := by decide +kernel
private theorem sW11_15 : SW11 1500 1600 := by decide +kernel
private theorem sW11_16 : SW11 1600 1700 := by decide +kernel
private theorem sW11_17 : SW11 1700 1800 := by decide +kernel
private theorem sW11_18 : SW11 1800 1900 := by decide +kernel
private theorem sW11_19 : SW11 1900 2000 := by decide +kernel
private theorem sW11_20 : SW11 2000 2002 := by decide +kernel
private theorem wf_ok_11 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 11 bank11_12_16) = true :=
  unpackRange 12 stateBankCell 11 bank11_12_16 2002 $
  checkRange_of_cuts (p := PW11) [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500, 1600, 1700, 1800, 1900, 2000, 2002] 0 (by decide)
    ⟨sW11_0, sW11_1, sW11_2, sW11_3, sW11_4, sW11_5, sW11_6, sW11_7, sW11_8, sW11_9, sW11_10, sW11_11, sW11_12, sW11_13, sW11_14, sW11_15, sW11_16, sW11_17, sW11_18, sW11_19, sW11_20, trivial⟩

theorem wf_ok_all (j : ℕ) (hj : j ≤ 11) :
    checkRange 0 2002 (checkWellFormedAt 12 stateBankCell j (bankAt12_16 j)) = true := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact wf_ok_0
  · exact wf_ok_1
  · exact wf_ok_2
  · exact wf_ok_3
  · exact wf_ok_4
  · exact wf_ok_5
  · exact wf_ok_6
  · exact wf_ok_7
  · exact wf_ok_8
  · exact wf_ok_9
  · exact wf_ok_10
  · exact wf_ok_11
  · omega

private abbrev PG : ℕ → Bool := GuardSchedule.scheduled 9 stateByRank9 (keyedAt 12 stateBankCell gBankQ12 bank11_12_16)
private abbrev SG (a b : ℕ) : Prop := checkRange a b PG = true
private theorem sG_0 : SG 0 32 := by decide +kernel
private theorem sG_1 : SG 32 64 := by decide +kernel
private theorem sG_2 : SG 64 96 := by decide +kernel
private theorem sG_3 : SG 96 128 := by decide +kernel
private theorem sG_4 : SG 128 160 := by decide +kernel
private theorem sG_5 : SG 160 192 := by decide +kernel
private theorem sG_6 : SG 192 224 := by decide +kernel
private theorem sG_7 : SG 224 256 := by decide +kernel
private theorem sG_8 : SG 256 288 := by decide +kernel
private theorem sG_9 : SG 288 320 := by decide +kernel
private theorem sG_10 : SG 320 352 := by decide +kernel
private theorem sG_11 : SG 352 384 := by decide +kernel
private theorem sG_12 : SG 384 416 := by decide +kernel
private theorem sG_13 : SG 416 448 := by decide +kernel
private theorem sG_14 : SG 448 480 := by decide +kernel
private theorem sG_15 : SG 480 512 := by decide +kernel
private theorem sG_16 : SG 512 544 := by decide +kernel
private theorem sG_17 : SG 544 576 := by decide +kernel
private theorem sG_18 : SG 576 608 := by decide +kernel
private theorem sG_19 : SG 608 640 := by decide +kernel
private theorem sG_20 : SG 640 672 := by decide +kernel
private theorem sG_21 : SG 672 704 := by decide +kernel
private theorem sG_22 : SG 704 736 := by decide +kernel
private theorem sG_23 : SG 736 768 := by decide +kernel
private theorem sG_24 : SG 768 800 := by decide +kernel
private theorem sG_25 : SG 800 832 := by decide +kernel
private theorem sG_26 : SG 832 864 := by decide +kernel
private theorem sG_27 : SG 864 896 := by decide +kernel
private theorem sG_28 : SG 896 928 := by decide +kernel
private theorem sG_29 : SG 928 960 := by decide +kernel
private theorem sG_30 : SG 960 992 := by decide +kernel
private theorem sG_31 : SG 992 1024 := by decide +kernel
private theorem sG_32 : SG 1024 1056 := by decide +kernel
private theorem sG_33 : SG 1056 1088 := by decide +kernel
private theorem sG_34 : SG 1088 1120 := by decide +kernel
private theorem sG_35 : SG 1120 1152 := by decide +kernel
private theorem sG_36 : SG 1152 1184 := by decide +kernel
private theorem sG_37 : SG 1184 1216 := by decide +kernel
private theorem sG_38 : SG 1216 1248 := by decide +kernel
private theorem sG_39 : SG 1248 1280 := by decide +kernel
private theorem sG_40 : SG 1280 1312 := by decide +kernel
private theorem sG_41 : SG 1312 1344 := by decide +kernel
private theorem sG_42 : SG 1344 1376 := by decide +kernel
private theorem sG_43 : SG 1376 1408 := by decide +kernel
private theorem sG_44 : SG 1408 1440 := by decide +kernel
private theorem sG_45 : SG 1440 1472 := by decide +kernel
private theorem sG_46 : SG 1472 1504 := by decide +kernel
private theorem sG_47 : SG 1504 1536 := by decide +kernel
private theorem sG_48 : SG 1536 1568 := by decide +kernel
private theorem sG_49 : SG 1568 1600 := by decide +kernel
private theorem sG_50 : SG 1600 1632 := by decide +kernel
private theorem sG_51 : SG 1632 1664 := by decide +kernel
private theorem sG_52 : SG 1664 1696 := by decide +kernel
private theorem sG_53 : SG 1696 1728 := by decide +kernel
private theorem sG_54 : SG 1728 1760 := by decide +kernel
private theorem sG_55 : SG 1760 1792 := by decide +kernel
private theorem sG_56 : SG 1792 1824 := by decide +kernel
private theorem sG_57 : SG 1824 1856 := by decide +kernel
private theorem sG_58 : SG 1856 1888 := by decide +kernel
private theorem sG_59 : SG 1888 1920 := by decide +kernel
private theorem sG_60 : SG 1920 1952 := by decide +kernel
private theorem sG_61 : SG 1952 1984 := by decide +kernel
private theorem sG_62 : SG 1984 2002 := by decide +kernel

theorem guard_ok : checkRange 0 2002 (checkGuardAt 12 stateBankCell gBankQ12 bank11_12_16) = true :=
  GuardSchedule.guardsNine 12 stateBankCell gBankQ12 bank11_12_16 $
  checkRange_of_cuts (p := PG) [32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448, 480, 512, 544, 576, 608, 640, 672, 704, 736, 768, 800, 832, 864, 896, 928, 960, 992, 1024, 1056, 1088, 1120, 1152, 1184, 1216, 1248, 1280, 1312, 1344, 1376, 1408, 1440, 1472, 1504, 1536, 1568, 1600, 1632, 1664, 1696, 1728, 1760, 1792, 1824, 1856, 1888, 1920, 1952, 1984, 2002] 0 (by decide)
    ⟨sG_0, sG_1, sG_2, sG_3, sG_4, sG_5, sG_6, sG_7, sG_8, sG_9, sG_10, sG_11, sG_12, sG_13, sG_14, sG_15, sG_16, sG_17, sG_18, sG_19, sG_20, sG_21, sG_22, sG_23, sG_24, sG_25, sG_26, sG_27, sG_28, sG_29, sG_30, sG_31, sG_32, sG_33, sG_34, sG_35, sG_36, sG_37, sG_38, sG_39, sG_40, sG_41, sG_42, sG_43, sG_44, sG_45, sG_46, sG_47, sG_48, sG_49, sG_50, sG_51, sG_52, sG_53, sG_54, sG_55, sG_56, sG_57, sG_58, sG_59, sG_60, sG_61, sG_62, trivial⟩

#print axioms natBank_unfold5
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
#print axioms sW0_0
#print axioms sW0_1
#print axioms sW0_2
#print axioms sW0_3
#print axioms sW0_4
#print axioms sW0_5
#print axioms sW0_6
#print axioms sW0_7
#print axioms sW0_8
#print axioms sW0_9
#print axioms sW0_10
#print axioms sW0_11
#print axioms sW0_12
#print axioms sW0_13
#print axioms sW0_14
#print axioms sW0_15
#print axioms sW0_16
#print axioms sW0_17
#print axioms sW0_18
#print axioms sW0_19
#print axioms sW0_20
#print axioms wf_ok_0
#print axioms sW1_0
#print axioms sW1_1
#print axioms sW1_2
#print axioms sW1_3
#print axioms sW1_4
#print axioms sW1_5
#print axioms sW1_6
#print axioms sW1_7
#print axioms sW1_8
#print axioms sW1_9
#print axioms sW1_10
#print axioms sW1_11
#print axioms sW1_12
#print axioms sW1_13
#print axioms sW1_14
#print axioms sW1_15
#print axioms sW1_16
#print axioms sW1_17
#print axioms sW1_18
#print axioms sW1_19
#print axioms sW1_20
#print axioms wf_ok_1
#print axioms sW2_0
#print axioms sW2_1
#print axioms sW2_2
#print axioms sW2_3
#print axioms sW2_4
#print axioms sW2_5
#print axioms sW2_6
#print axioms sW2_7
#print axioms sW2_8
#print axioms sW2_9
#print axioms sW2_10
#print axioms sW2_11
#print axioms sW2_12
#print axioms sW2_13
#print axioms sW2_14
#print axioms sW2_15
#print axioms sW2_16
#print axioms sW2_17
#print axioms sW2_18
#print axioms sW2_19
#print axioms sW2_20
#print axioms wf_ok_2
#print axioms sW5_0
#print axioms sW5_1
#print axioms sW5_2
#print axioms sW5_3
#print axioms sW5_4
#print axioms sW5_5
#print axioms sW5_6
#print axioms sW5_7
#print axioms sW5_8
#print axioms sW5_9
#print axioms sW5_10
#print axioms sW5_11
#print axioms sW5_12
#print axioms sW5_13
#print axioms sW5_14
#print axioms sW5_15
#print axioms sW5_16
#print axioms sW5_17
#print axioms sW5_18
#print axioms sW5_19
#print axioms sW5_20
#print axioms wf_ok_5
#print axioms sW6_0
#print axioms sW6_1
#print axioms sW6_2
#print axioms sW6_3
#print axioms sW6_4
#print axioms sW6_5
#print axioms sW6_6
#print axioms sW6_7
#print axioms sW6_8
#print axioms sW6_9
#print axioms sW6_10
#print axioms sW6_11
#print axioms sW6_12
#print axioms sW6_13
#print axioms sW6_14
#print axioms sW6_15
#print axioms sW6_16
#print axioms sW6_17
#print axioms sW6_18
#print axioms sW6_19
#print axioms sW6_20
#print axioms wf_ok_6
#print axioms sW7_0
#print axioms sW7_1
#print axioms sW7_2
#print axioms sW7_3
#print axioms sW7_4
#print axioms sW7_5
#print axioms sW7_6
#print axioms sW7_7
#print axioms sW7_8
#print axioms sW7_9
#print axioms sW7_10
#print axioms sW7_11
#print axioms sW7_12
#print axioms sW7_13
#print axioms sW7_14
#print axioms sW7_15
#print axioms sW7_16
#print axioms sW7_17
#print axioms sW7_18
#print axioms sW7_19
#print axioms sW7_20
#print axioms wf_ok_7
#print axioms sW8_0
#print axioms sW8_1
#print axioms sW8_2
#print axioms sW8_3
#print axioms sW8_4
#print axioms sW8_5
#print axioms sW8_6
#print axioms sW8_7
#print axioms sW8_8
#print axioms sW8_9
#print axioms sW8_10
#print axioms sW8_11
#print axioms sW8_12
#print axioms sW8_13
#print axioms sW8_14
#print axioms sW8_15
#print axioms sW8_16
#print axioms sW8_17
#print axioms sW8_18
#print axioms sW8_19
#print axioms sW8_20
#print axioms wf_ok_8
#print axioms sW9_0
#print axioms sW9_1
#print axioms sW9_2
#print axioms sW9_3
#print axioms sW9_4
#print axioms sW9_5
#print axioms sW9_6
#print axioms sW9_7
#print axioms sW9_8
#print axioms sW9_9
#print axioms sW9_10
#print axioms sW9_11
#print axioms sW9_12
#print axioms sW9_13
#print axioms sW9_14
#print axioms sW9_15
#print axioms sW9_16
#print axioms sW9_17
#print axioms sW9_18
#print axioms sW9_19
#print axioms sW9_20
#print axioms wf_ok_9
#print axioms sW10_0
#print axioms sW10_1
#print axioms sW10_2
#print axioms sW10_3
#print axioms sW10_4
#print axioms sW10_5
#print axioms sW10_6
#print axioms sW10_7
#print axioms sW10_8
#print axioms sW10_9
#print axioms sW10_10
#print axioms sW10_11
#print axioms sW10_12
#print axioms sW10_13
#print axioms sW10_14
#print axioms sW10_15
#print axioms sW10_16
#print axioms sW10_17
#print axioms sW10_18
#print axioms sW10_19
#print axioms sW10_20
#print axioms wf_ok_10
#print axioms sW11_0
#print axioms sW11_1
#print axioms sW11_2
#print axioms sW11_3
#print axioms sW11_4
#print axioms sW11_5
#print axioms sW11_6
#print axioms sW11_7
#print axioms sW11_8
#print axioms sW11_9
#print axioms sW11_10
#print axioms sW11_11
#print axioms sW11_12
#print axioms sW11_13
#print axioms sW11_14
#print axioms sW11_15
#print axioms sW11_16
#print axioms sW11_17
#print axioms sW11_18
#print axioms sW11_19
#print axioms sW11_20
#print axioms wf_ok_11
#print axioms sG_0
#print axioms sG_1
#print axioms sG_2
#print axioms sG_3
#print axioms sG_4
#print axioms sG_5
#print axioms sG_6
#print axioms sG_7
#print axioms sG_8
#print axioms sG_9
#print axioms sG_10
#print axioms sG_11
#print axioms sG_12
#print axioms sG_13
#print axioms sG_14
#print axioms sG_15
#print axioms sG_16
#print axioms sG_17
#print axioms sG_18
#print axioms sG_19
#print axioms sG_20
#print axioms sG_21
#print axioms sG_22
#print axioms sG_23
#print axioms sG_24
#print axioms sG_25
#print axioms sG_26
#print axioms sG_27
#print axioms sG_28
#print axioms sG_29
#print axioms sG_30
#print axioms sG_31
#print axioms sG_32
#print axioms sG_33
#print axioms sG_34
#print axioms sG_35
#print axioms sG_36
#print axioms sG_37
#print axioms sG_38
#print axioms sG_39
#print axioms sG_40
#print axioms sG_41
#print axioms sG_42
#print axioms sG_43
#print axioms sG_44
#print axioms sG_45
#print axioms sG_46
#print axioms sG_47
#print axioms sG_48
#print axioms sG_49
#print axioms sG_50
#print axioms sG_51
#print axioms sG_52
#print axioms sG_53
#print axioms sG_54
#print axioms sG_55
#print axioms sG_56
#print axioms sG_57
#print axioms sG_58
#print axioms sG_59
#print axioms sG_60
#print axioms sG_61
#print axioms sG_62
#print axioms gBankQ12_eq
#print axioms radBank12_16_eq
#print axioms wf_ok_all
#print axioms guard_ok
end Uniform2754.ChainDetailed.Product.Cell12_16.JointProbe
