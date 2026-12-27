import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell18_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(18, 16)` is the bank table.
Statement first. `G18_16_eq_bankG : G18_16 = bankG 18` (from `gBankQ18_eq : gBankQ18 = buildGuardFeeBank 18`, and `G18_16 = guardOf 18 gBankQ18`).
`cellTableV2_18_16_G`: for every `hscalar`, `(cellTableV2_18_16 hscalar).G = bankG 18`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell18_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G18_16_eq_bankG : G18_16 = bankG 18 := by
  funext s r
  unfold G18_16 guardOf bankG
  rw [gBankQ18_eq]

theorem cellTableV2_18_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L18_16) :
    (cellTableV2_18_16 hscalar).G = bankG 18 :=
  G18_16_eq_bankG

#print axioms G18_16_eq_bankG
#print axioms cellTableV2_18_16_G
end
end Uniform2754.ChainDetailed.Product.Cell18_16
