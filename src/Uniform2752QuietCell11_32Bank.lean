import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell11_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(11, 32)` is the bank table.
Statement first. `G11_32_eq_bankG : G11_32 = bankG 11` (from `gBankQ11_eq : gBankQ11 = buildGuardFeeBank 11`, and `G11_32 = guardOf 11 gBankQ11`).
`cellTableV2_11_32_G`: for every `hscalar`, `(cellTableV2_11_32 hscalar).G = bankG 11`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell11_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G11_32_eq_bankG : G11_32 = bankG 11 := by
  funext s r
  unfold G11_32 guardOf bankG
  rw [gBankQ11_eq]

theorem cellTableV2_11_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L11_32) :
    (cellTableV2_11_32 hscalar).G = bankG 11 :=
  G11_32_eq_bankG

#print axioms G11_32_eq_bankG
#print axioms cellTableV2_11_32_G
end
end Uniform2754.ChainDetailed.Product.Cell11_32
