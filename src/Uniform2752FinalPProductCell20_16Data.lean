import Uniform2752FinalPProductCell20_16Defs
import Uniform2752FinalPProductCell20_16StepA
import Uniform2752FinalPProductCell20_16StepB2
import Uniform2752FinalPProductCell20_16StepC1
import Uniform2752FinalPProductCell20_16StepC
import Uniform2752FinalPProductCell20_16StepD1
import Uniform2752FinalPProductCell20_16StepD
import Uniform2752FinalPProductCell20_16StepE1
import Uniform2752FinalPProductCell20_16StepE
import Uniform2752FinalPProductCell20_16StepF
import Uniform2752FinalPProductCell20_16StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell20_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 20 16 9 rad20_16 quota20_16
   stateBankCell sharedEBank panelOnes panelMask j (bankAt20_16 j) (bankAt20_16 (j + 1))) = true := by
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
theorem receipt0_20_16 : Receipt 20 V20_16 O20_16 G20_16 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe20_16 : OffersOK 20 Oe20_16 :=
 offersOK_of_receipt (receipt0_20_16 : Receipt 20 V20_16 (offersOf 20 16 rad20_16 quota20_16 sharedEBank) G20_16)
theorem receipt20_16 : Receipt 20 V20_16 (roundOffers Oe20_16) G20_16 :=
 receiptExactOf (receipt0_20_16 : Receipt 20 V20_16 (offersOf 20 16 rad20_16 quota20_16 sharedEBank) G20_16)
#print axioms step_ok_all
#print axioms hOe20_16
#print axioms receipt20_16
end
end Uniform2754.ChainDetailed.Product.Cell20_16
