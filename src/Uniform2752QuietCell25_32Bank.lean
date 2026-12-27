import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell25_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(25, 32)` is the bank table.
Statement first. `G25_32_eq_bankG : G25_32 = bankG 25` (from `gBankQ25_eq : gBankQ25 = buildGuardFeeBank 25`, and `G25_32 = guardOf 25 gBankQ25`).
`cellTableV2_25_32_G`: for every `hscalar`, `(cellTableV2_25_32 hscalar).G = bankG 25`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell25_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G25_32_eq_bankG : G25_32 = bankG 25 := by
  funext s r
  unfold G25_32 guardOf bankG
  rw [gBankQ25_eq]

theorem cellTableV2_25_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L25_32) :
    (cellTableV2_25_32 hscalar).G = bankG 25 :=
  G25_32_eq_bankG

#print axioms G25_32_eq_bankG
#print axioms cellTableV2_25_32_G
end
end Uniform2754.ChainDetailed.Product.Cell25_32
