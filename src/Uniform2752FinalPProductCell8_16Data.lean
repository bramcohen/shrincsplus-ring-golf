import Uniform2752FinalPProductCell8_16Defs
import Uniform2752FinalPProductCell8_16StepA
import Uniform2752FinalPProductCell8_16StepB
import Uniform2752FinalPProductCell8_16StepC
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell8_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16
   stateBankCell sharedEBank panelOnes panelMask j (bankAt8_16 j) (bankAt8_16 (j + 1))) = true := by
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
theorem receipt8_16 : Receipt 8 V8_16 O8_16 G8_16 :=
 receiptOfCellChecks rfl checkRankInv8_ok wf_ok_all step_ok_all guard_ok
#print axioms step_ok_all
#print axioms receipt8_16
end
end Uniform2754.ChainDetailed.Product.Cell8_16
