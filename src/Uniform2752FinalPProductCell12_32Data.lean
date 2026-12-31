import Uniform2752FinalPProductCell12_32Defs
import Uniform2752FinalPProductCell12_32StepA
import Uniform2752FinalPProductCell12_32StepB2
import Uniform2752FinalPProductCell12_32StepC1
import Uniform2752FinalPProductCell12_32StepC
import Uniform2752FinalPProductCell12_32StepD1
import Uniform2752FinalPProductCell12_32StepD
import Uniform2752FinalPProductCell12_32StepE1
import Uniform2752FinalPProductCell12_32StepE
import Uniform2752FinalPProductCell12_32StepF
import Uniform2752FinalPProductCell12_32StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell12_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 12 32 9 rad12_32 quota12_32
   stateBankCell sharedEBank panelOnes panelMask j (bankAt12_32 j) (bankAt12_32 (j + 1))) = true := by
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
theorem receipt0_12_32 : Receipt 12 V12_32 O12_32 G12_32 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe12_32 : OffersOK 12 Oe12_32 :=
 offersOK_of_receipt (receipt0_12_32 : Receipt 12 V12_32 (offersOf 12 32 rad12_32 quota12_32 sharedEBank) G12_32)
theorem receipt12_32 : Receipt 12 V12_32 (roundOffers Oe12_32) G12_32 :=
 receiptExactOf (receipt0_12_32 : Receipt 12 V12_32 (offersOf 12 32 rad12_32 quota12_32 sharedEBank) G12_32)
#print axioms step_ok_all
#print axioms hOe12_32
#print axioms receipt12_32
end
end Uniform2754.ChainDetailed.Product.Cell12_32
