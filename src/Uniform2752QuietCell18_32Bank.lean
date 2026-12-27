import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell18_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(18, 32)` is the bank table.
Statement first. `G18_32_eq_bankG : G18_32 = bankG 18` (from `gBankQ18_eq : gBankQ18 = buildGuardFeeBank 18`, and `G18_32 = guardOf 18 gBankQ18`).
`cellTableV2_18_32_G`: for every `hscalar`, `(cellTableV2_18_32 hscalar).G = bankG 18`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell18_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G18_32_eq_bankG : G18_32 = bankG 18 := by
  funext s r
  unfold G18_32 guardOf bankG
  rw [gBankQ18_eq]

theorem cellTableV2_18_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L18_32) :
    (cellTableV2_18_32 hscalar).G = bankG 18 :=
  G18_32_eq_bankG

#print axioms G18_32_eq_bankG
#print axioms cellTableV2_18_32_G
end
end Uniform2754.ChainDetailed.Product.Cell18_32
