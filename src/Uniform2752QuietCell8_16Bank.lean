import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell8_16V2

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(8, 16)` is the bank table.
Statement first. `G8_16_eq_bankG : G8_16 = bankG 8` (from `gBankQ8_eq : gBankQ8 = buildGuardFeeBank 8`, and `G8_16 = guardOf 8 gBankQ8`).
`cellTableV2_8_16_G`: `cellTableV2_8_16.G = bankG 8`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell8_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G8_16_eq_bankG : G8_16 = bankG 8 := by
  funext s r
  unfold G8_16 guardOf bankG
  rw [gBankQ8_eq]

theorem cellTableV2_8_16_G : cellTableV2_8_16.G = bankG 8 :=
  G8_16_eq_bankG

#print axioms G8_16_eq_bankG
#print axioms cellTableV2_8_16_G
end
end Uniform2754.ChainDetailed.Product.Cell8_16
