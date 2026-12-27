import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell10_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(10, 16)` is the bank table.
Statement first. `G10_16_eq_bankG : G10_16 = bankG 10` (from `gBankQ10_eq : gBankQ10 = buildGuardFeeBank 10`, and `G10_16 = guardOf 10 gBankQ10`).
`cellTableV2_10_16_G`: for every `hscalar`, `(cellTableV2_10_16 hscalar).G = bankG 10`, so `CellTableCV2.bounds_bank` applies to this
table with no model hypothesis.
The hypotheses are jointly satisfiable (`hscalar` is the cell's own open input, as in `cellTableV2_10_16`). -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell10_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G10_16_eq_bankG : G10_16 = bankG 10 := by
  funext s r
  unfold G10_16 guardOf bankG
  rw [gBankQ10_eq]

theorem cellTableV2_10_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L10_16) :
    (cellTableV2_10_16 hscalar).G = bankG 10 :=
  G10_16_eq_bankG

#print axioms G10_16_eq_bankG
#print axioms cellTableV2_10_16_G
end
end Uniform2754.ChainDetailed.Product.Cell10_16
