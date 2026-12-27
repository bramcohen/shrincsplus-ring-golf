import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell13_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(13, 16)` is the bank table.
Statement first. `G13_16_eq_bankG : G13_16 = bankG 13` (from `gBankQ13_eq : gBankQ13 = buildGuardFeeBank 13`, and `G13_16 = guardOf 13 gBankQ13`).
`cellTableV2_13_16_G`: for every `hscalar`, `(cellTableV2_13_16 hscalar).G = bankG 13`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell13_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G13_16_eq_bankG : G13_16 = bankG 13 := by
  funext s r
  unfold G13_16 guardOf bankG
  rw [gBankQ13_eq]

theorem cellTableV2_13_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L13_16) :
    (cellTableV2_13_16 hscalar).G = bankG 13 :=
  G13_16_eq_bankG

#print axioms G13_16_eq_bankG
#print axioms cellTableV2_13_16_G
end
end Uniform2754.ChainDetailed.Product.Cell13_16
