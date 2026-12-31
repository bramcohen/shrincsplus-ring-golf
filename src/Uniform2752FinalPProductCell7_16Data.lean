import Uniform2752FinalPProductCell7_16Defs
import Uniform2752FinalPProductCell7_16StepA
import Uniform2752FinalPProductCell7_16StepB
import Uniform2752FinalPProductCell7_16StepC
import Uniform2752FinalPProductEBankDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell7_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
theorem step_ok_all (j : ℕ) (hj : j < 11) :
  checkRange 0 792 (checkStepAt 7 16 7 rad7_16 quota7_16
   stateBankCell sharedEBank panelOnes panelMask j (bankAt7_16 j) (bankAt7_16 (j + 1))) = true := by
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
theorem receipt7_16 : Receipt 7 V7_16 O7_16 G7_16 :=
 receiptOfCellChecks rfl checkRankInv7_ok wf_ok_all step_ok_all guard_ok
#print axioms step_ok_all
#print axioms receipt7_16
end
end Uniform2754.ChainDetailed.Product.Cell7_16
