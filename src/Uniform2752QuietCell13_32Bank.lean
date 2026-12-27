import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell13_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(13, 32)` is the bank table.
Statement first. `G13_32_eq_bankG : G13_32 = bankG 13` (from `gBankQ13_eq : gBankQ13 = buildGuardFeeBank 13`, and `G13_32 = guardOf 13 gBankQ13`).
`cellTableV2_13_32_G`: for every `hscalar`, `(cellTableV2_13_32 hscalar).G = bankG 13`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell13_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G13_32_eq_bankG : G13_32 = bankG 13 := by
  funext s r
  unfold G13_32 guardOf bankG
  rw [gBankQ13_eq]

theorem cellTableV2_13_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L13_32) :
    (cellTableV2_13_32 hscalar).G = bankG 13 :=
  G13_32_eq_bankG

#print axioms G13_32_eq_bankG
#print axioms cellTableV2_13_32_G
end
end Uniform2754.ChainDetailed.Product.Cell13_32
