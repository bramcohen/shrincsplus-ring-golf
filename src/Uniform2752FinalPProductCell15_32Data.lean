import Uniform2752FinalPProductCell15_32Defs
import Uniform2752FinalPProductCell15_32StepA
import Uniform2752FinalPProductCell15_32StepB2
import Uniform2752FinalPProductCell15_32StepC1
import Uniform2752FinalPProductCell15_32StepC
import Uniform2752FinalPProductCell15_32StepD1
import Uniform2752FinalPProductCell15_32StepD
import Uniform2752FinalPProductCell15_32StepE1
import Uniform2752FinalPProductCell15_32StepE
import Uniform2752FinalPProductCell15_32StepF
import Uniform2752FinalPProductCell15_32StepG
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell15_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 2002 (checkStepAt 15 32 9 rad15_32 quota15_32
   stateBankCell sharedEBank panelOnes panelMask j (bankAt15_32 j) (bankAt15_32 (j + 1))) = true := by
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
theorem receipt0_15_32 : Receipt 15 V15_32 O15_32 G15_32 :=
 receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok
theorem hOe15_32 : OffersOK 15 Oe15_32 :=
 offersOK_of_receipt (receipt0_15_32 : Receipt 15 V15_32 (offersOf 15 32 rad15_32 quota15_32 sharedEBank) G15_32)
theorem receipt15_32 : Receipt 15 V15_32 (roundOffers Oe15_32) G15_32 :=
 receiptExactOf (receipt0_15_32 : Receipt 15 V15_32 (offersOf 15 32 rad15_32 quota15_32 sharedEBank) G15_32)
#print axioms step_ok_all
#print axioms hOe15_32
#print axioms receipt15_32
end
end Uniform2754.ChainDetailed.Product.Cell15_32
