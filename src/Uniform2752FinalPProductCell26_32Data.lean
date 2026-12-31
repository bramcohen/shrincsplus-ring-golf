import Uniform2752FinalPProductCell26_32Defs
import Uniform2752FinalPProductCell26_32StepA
import Uniform2752FinalPProductCell26_32StepB2
import Uniform2752FinalPProductCell26_32StepC1
import Uniform2752FinalPProductCell26_32StepC
import Uniform2752FinalPProductCell26_32StepD1
import Uniform2752FinalPProductCell26_32StepD
import Uniform2752FinalPProductCell26_32StepE1
import Uniform2752FinalPProductCell26_32StepE
import Uniform2752FinalPProductCell26_32StepF
import Uniform2752FinalPProductCell26_32StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell26_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 26 32 9 rad26_32 quota26_32
   stateBankCell sharedEBank panelOnes panelMask j (bankAt26_32 j) (bankAt26_32 (j + 1))) = true := by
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
theorem receipt0_26_32 : Receipt 26 V26_32 O26_32 G26_32 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe26_32 : OffersOK 26 Oe26_32 :=
 offersOK_of_receipt (receipt0_26_32 : Receipt 26 V26_32 (offersOf 26 32 rad26_32 quota26_32 sharedEBank) G26_32)
theorem receipt26_32 : Receipt 26 V26_32 (roundOffers Oe26_32) G26_32 :=
 receiptExactOf (receipt0_26_32 : Receipt 26 V26_32 (offersOf 26 32 rad26_32 quota26_32 sharedEBank) G26_32)
#print axioms step_ok_all
#print axioms hOe26_32
#print axioms receipt26_32
end
end Uniform2754.ChainDetailed.Product.Cell26_32
