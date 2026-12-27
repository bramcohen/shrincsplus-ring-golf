import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell17_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(17, 16)` is the bank table.
Statement first. `G17_16_eq_bankG : G17_16 = bankG 17` (from `gBankQ17_eq : gBankQ17 = buildGuardFeeBank 17`, and `G17_16 = guardOf 17 gBankQ17`).
`cellTableV2_17_16_G`: for every `hscalar`, `(cellTableV2_17_16 hscalar).G = bankG 17`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell17_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G17_16_eq_bankG : G17_16 = bankG 17 := by
  funext s r
  unfold G17_16 guardOf bankG
  rw [gBankQ17_eq]

theorem cellTableV2_17_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L17_16) :
    (cellTableV2_17_16 hscalar).G = bankG 17 :=
  G17_16_eq_bankG

#print axioms G17_16_eq_bankG
#print axioms cellTableV2_17_16_G
end
end Uniform2754.ChainDetailed.Product.Cell17_16
