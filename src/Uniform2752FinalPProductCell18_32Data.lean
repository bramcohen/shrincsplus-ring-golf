import Uniform2752FinalPProductCell18_32Defs
import Uniform2752FinalPProductCell18_32StepA
import Uniform2752FinalPProductCell18_32StepB2
import Uniform2752FinalPProductCell18_32StepC1
import Uniform2752FinalPProductCell18_32StepC
import Uniform2752FinalPProductCell18_32StepD1
import Uniform2752FinalPProductCell18_32StepD
import Uniform2752FinalPProductCell18_32StepE1
import Uniform2752FinalPProductCell18_32StepE
import Uniform2752FinalPProductCell18_32StepF
import Uniform2752FinalPProductCell18_32StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell18_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 18 32 9 rad18_32 quota18_32
   stateBankCell sharedEBank panelOnes panelMask j (bankAt18_32 j) (bankAt18_32 (j + 1))) = true := by
 rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
 · exact step_block_0
 · exact step_block_1
 · exact step_block_2
 · exact step_block_3
 · exact step_block_4
 · exact step_block_5
 · exact step_block_6
 · exact step_block_7
 · exact step_block_8
 · exact step_block_9
 · exact step_block_10
 · omega
noncomputable section
theorem receipt0_18_32 : Receipt 18 V18_32 O18_32 G18_32 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe18_32 : OffersOK 18 Oe18_32 :=
 offersOK_of_receipt (receipt0_18_32 : Receipt 18 V18_32 (offersOf 18 32 rad18_32 quota18_32 sharedEBank) G18_32)
theorem receipt18_32 : Receipt 18 V18_32 (roundOffers Oe18_32) G18_32 :=
 receiptExactOf (receipt0_18_32 : Receipt 18 V18_32 (offersOf 18 32 rad18_32 quota18_32 sharedEBank) G18_32)
#print axioms step_ok_all
#print axioms hOe18_32
#print axioms receipt18_32
end
end Uniform2754.ChainDetailed.Product.Cell18_32
