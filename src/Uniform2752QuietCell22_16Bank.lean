import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell22_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(22, 16)` is the bank table.
Statement first. `G22_16_eq_bankG : G22_16 = bankG 22` (from `gBankQ22_eq : gBankQ22 = buildGuardFeeBank 22`, and `G22_16 = guardOf 22 gBankQ22`).
`cellTableV2_22_16_G`: for every `hscalar`, `(cellTableV2_22_16 hscalar).G = bankG 22`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell22_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G22_16_eq_bankG : G22_16 = bankG 22 := by
  funext s r
  unfold G22_16 guardOf bankG
  rw [gBankQ22_eq]

theorem cellTableV2_22_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L22_16) :
    (cellTableV2_22_16 hscalar).G = bankG 22 :=
  G22_16_eq_bankG

#print axioms G22_16_eq_bankG
#print axioms cellTableV2_22_16_G
end
end Uniform2754.ChainDetailed.Product.Cell22_16
