import Uniform2752FinalPProductCell20_32Defs
import Uniform2752FinalPProductCell20_32StepA
import Uniform2752FinalPProductCell20_32StepB2
import Uniform2752FinalPProductCell20_32StepC1
import Uniform2752FinalPProductCell20_32StepC
import Uniform2752FinalPProductCell20_32StepD1
import Uniform2752FinalPProductCell20_32StepD
import Uniform2752FinalPProductCell20_32StepE1
import Uniform2752FinalPProductCell20_32StepE
import Uniform2752FinalPProductCell20_32StepF
import Uniform2752FinalPProductCell20_32StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell20_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 20 32 9 rad20_32 quota20_32
   stateBankCell sharedEBank panelOnes panelMask j (bankAt20_32 j) (bankAt20_32 (j + 1))) = true := by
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
theorem receipt0_20_32 : Receipt 20 V20_32 O20_32 G20_32 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe20_32 : OffersOK 20 Oe20_32 :=
 offersOK_of_receipt (receipt0_20_32 : Receipt 20 V20_32 (offersOf 20 32 rad20_32 quota20_32 sharedEBank) G20_32)
theorem receipt20_32 : Receipt 20 V20_32 (roundOffers Oe20_32) G20_32 :=
 receiptExactOf (receipt0_20_32 : Receipt 20 V20_32 (offersOf 20 32 rad20_32 quota20_32 sharedEBank) G20_32)
#print axioms step_ok_all
#print axioms hOe20_32
#print axioms receipt20_32
end
end Uniform2754.ChainDetailed.Product.Cell20_32
