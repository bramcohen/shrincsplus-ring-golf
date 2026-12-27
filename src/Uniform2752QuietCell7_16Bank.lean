import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell7_16V2

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(7, 16)` is the bank table.
Statement first. `G7_16_eq_bankG : G7_16 = bankG 7` (from `gBankQ7_eq : gBankQ7 = buildGuardFeeBank 7`, and `G7_16 = guardOf 7 gBankQ7`).
`cellTableV2_7_16_G`: `cellTableV2_7_16.G = bankG 7`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell7_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G7_16_eq_bankG : G7_16 = bankG 7 := by
  funext s r
  unfold G7_16 guardOf bankG
  rw [gBankQ7_eq]

theorem cellTableV2_7_16_G : cellTableV2_7_16.G = bankG 7 :=
  G7_16_eq_bankG

#print axioms G7_16_eq_bankG
#print axioms cellTableV2_7_16_G
end
end Uniform2754.ChainDetailed.Product.Cell7_16
