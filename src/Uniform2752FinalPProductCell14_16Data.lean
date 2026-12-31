import Uniform2752FinalPProductCell14_16Defs
import Uniform2752FinalPProductCell14_16StepA
import Uniform2752FinalPProductCell14_16StepB2
import Uniform2752FinalPProductCell14_16StepC1
import Uniform2752FinalPProductCell14_16StepC
import Uniform2752FinalPProductCell14_16StepD1
import Uniform2752FinalPProductCell14_16StepD
import Uniform2752FinalPProductCell14_16StepE1
import Uniform2752FinalPProductCell14_16StepE
import Uniform2752FinalPProductCell14_16StepF
import Uniform2752FinalPProductCell14_16StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell14_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 14 16 9 rad14_16 quota14_16
   stateBankCell sharedEBank panelOnes panelMask j (bankAt14_16 j) (bankAt14_16 (j + 1))) = true := by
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
theorem receipt0_14_16 : Receipt 14 V14_16 O14_16 G14_16 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe14_16 : OffersOK 14 Oe14_16 :=
 offersOK_of_receipt (receipt0_14_16 : Receipt 14 V14_16 (offersOf 14 16 rad14_16 quota14_16 sharedEBank) G14_16)
theorem receipt14_16 : Receipt 14 V14_16 (roundOffers Oe14_16) G14_16 :=
 receiptExactOf (receipt0_14_16 : Receipt 14 V14_16 (offersOf 14 16 rad14_16 quota14_16 sharedEBank) G14_16)
#print axioms step_ok_all
#print axioms hOe14_16
#print axioms receipt14_16
end
end Uniform2754.ChainDetailed.Product.Cell14_16
