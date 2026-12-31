import Uniform2752FinalPProductCell26_16Defs
import Uniform2752FinalPProductCell26_16StepA
import Uniform2752FinalPProductCell26_16StepB2
import Uniform2752FinalPProductCell26_16StepC1
import Uniform2752FinalPProductCell26_16StepC
import Uniform2752FinalPProductCell26_16StepD1
import Uniform2752FinalPProductCell26_16StepD
import Uniform2752FinalPProductCell26_16StepE1
import Uniform2752FinalPProductCell26_16StepE
import Uniform2752FinalPProductCell26_16StepF
import Uniform2752FinalPProductCell26_16StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell26_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 26 16 9 rad26_16 quota26_16
   stateBankCell sharedEBank panelOnes panelMask j (bankAt26_16 j) (bankAt26_16 (j + 1))) = true := by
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
theorem receipt0_26_16 : Receipt 26 V26_16 O26_16 G26_16 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe26_16 : OffersOK 26 Oe26_16 :=
 offersOK_of_receipt (receipt0_26_16 : Receipt 26 V26_16 (offersOf 26 16 rad26_16 quota26_16 sharedEBank) G26_16)
theorem receipt26_16 : Receipt 26 V26_16 (roundOffers Oe26_16) G26_16 :=
 receiptExactOf (receipt0_26_16 : Receipt 26 V26_16 (offersOf 26 16 rad26_16 quota26_16 sharedEBank) G26_16)
#print axioms step_ok_all
#print axioms hOe26_16
#print axioms receipt26_16
end
end Uniform2754.ChainDetailed.Product.Cell26_16
