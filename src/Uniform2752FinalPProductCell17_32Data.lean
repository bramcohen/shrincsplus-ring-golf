import Uniform2752FinalPProductCell17_32Defs
import Uniform2752FinalPProductCell17_32StepA
import Uniform2752FinalPProductCell17_32StepB2
import Uniform2752FinalPProductCell17_32StepC1
import Uniform2752FinalPProductCell17_32StepC
import Uniform2752FinalPProductCell17_32StepD1
import Uniform2752FinalPProductCell17_32StepD
import Uniform2752FinalPProductCell17_32StepE1
import Uniform2752FinalPProductCell17_32StepE
import Uniform2752FinalPProductCell17_32StepF
import Uniform2752FinalPProductCell17_32StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell17_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 17 32 9 rad17_32 quota17_32
   stateBankCell sharedEBank panelOnes panelMask j (bankAt17_32 j) (bankAt17_32 (j + 1))) = true := by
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
theorem receipt0_17_32 : Receipt 17 V17_32 O17_32 G17_32 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe17_32 : OffersOK 17 Oe17_32 :=
 offersOK_of_receipt (receipt0_17_32 : Receipt 17 V17_32 (offersOf 17 32 rad17_32 quota17_32 sharedEBank) G17_32)
theorem receipt17_32 : Receipt 17 V17_32 (roundOffers Oe17_32) G17_32 :=
 receiptExactOf (receipt0_17_32 : Receipt 17 V17_32 (offersOf 17 32 rad17_32 quota17_32 sharedEBank) G17_32)
#print axioms step_ok_all
#print axioms hOe17_32
#print axioms receipt17_32
end
end Uniform2754.ChainDetailed.Product.Cell17_32
