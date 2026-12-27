import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell12_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(12, 32)` is the bank table.
Statement first. `G12_32_eq_bankG : G12_32 = bankG 12` (from `gBankQ12_eq : gBankQ12 = buildGuardFeeBank 12`, and `G12_32 = guardOf 12 gBankQ12`).
`cellTableV2_12_32_G`: for every `hscalar`, `(cellTableV2_12_32 hscalar).G = bankG 12`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell12_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G12_32_eq_bankG : G12_32 = bankG 12 := by
  funext s r
  unfold G12_32 guardOf bankG
  rw [gBankQ12_eq]

theorem cellTableV2_12_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L12_32) :
    (cellTableV2_12_32 hscalar).G = bankG 12 :=
  G12_32_eq_bankG

#print axioms G12_32_eq_bankG
#print axioms cellTableV2_12_32_G
end
end Uniform2754.ChainDetailed.Product.Cell12_32
