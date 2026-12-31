import Uniform2752FinalPProductCell11_32Defs
import Uniform2752FinalPProductCell11_32StepA
import Uniform2752FinalPProductCell11_32StepB2
import Uniform2752FinalPProductCell11_32StepC1
import Uniform2752FinalPProductCell11_32StepC
import Uniform2752FinalPProductCell11_32StepD1
import Uniform2752FinalPProductCell11_32StepD
import Uniform2752FinalPProductCell11_32StepE1
import Uniform2752FinalPProductCell11_32StepE
import Uniform2752FinalPProductCell11_32StepF
import Uniform2752FinalPProductCell11_32StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell11_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 11 32 9 rad11_32 quota11_32
   stateBankCell sharedEBank panelOnes panelMask j (bankAt11_32 j) (bankAt11_32 (j + 1))) = true := by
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
theorem receipt0_11_32 : Receipt 11 V11_32 O11_32 G11_32 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe11_32 : OffersOK 11 Oe11_32 :=
 offersOK_of_receipt (receipt0_11_32 : Receipt 11 V11_32 (offersOf 11 32 rad11_32 quota11_32 sharedEBank) G11_32)
theorem receipt11_32 : Receipt 11 V11_32 (roundOffers Oe11_32) G11_32 :=
 receiptExactOf (receipt0_11_32 : Receipt 11 V11_32 (offersOf 11 32 rad11_32 quota11_32 sharedEBank) G11_32)
#print axioms step_ok_all
#print axioms hOe11_32
#print axioms receipt11_32
end
end Uniform2754.ChainDetailed.Product.Cell11_32
