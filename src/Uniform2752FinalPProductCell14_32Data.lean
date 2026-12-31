import Uniform2752FinalPProductCell14_32Defs
import Uniform2752FinalPProductCell14_32StepA
import Uniform2752FinalPProductCell14_32StepB2
import Uniform2752FinalPProductCell14_32StepC1
import Uniform2752FinalPProductCell14_32StepC
import Uniform2752FinalPProductCell14_32StepD1
import Uniform2752FinalPProductCell14_32StepD
import Uniform2752FinalPProductCell14_32StepE1
import Uniform2752FinalPProductCell14_32StepE
import Uniform2752FinalPProductCell14_32StepF
import Uniform2752FinalPProductCell14_32StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell14_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 14 32 9 rad14_32 quota14_32
   stateBankCell sharedEBank panelOnes panelMask j (bankAt14_32 j) (bankAt14_32 (j + 1))) = true := by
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
theorem receipt0_14_32 : Receipt 14 V14_32 O14_32 G14_32 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe14_32 : OffersOK 14 Oe14_32 :=
 offersOK_of_receipt (receipt0_14_32 : Receipt 14 V14_32 (offersOf 14 32 rad14_32 quota14_32 sharedEBank) G14_32)
theorem receipt14_32 : Receipt 14 V14_32 (roundOffers Oe14_32) G14_32 :=
 receiptExactOf (receipt0_14_32 : Receipt 14 V14_32 (offersOf 14 32 rad14_32 quota14_32 sharedEBank) G14_32)
#print axioms step_ok_all
#print axioms hOe14_32
#print axioms receipt14_32
end
end Uniform2754.ChainDetailed.Product.Cell14_32
