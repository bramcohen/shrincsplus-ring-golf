import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell9_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(9, 32)` is the bank table.
Statement first. `G9_32_eq_bankG : G9_32 = bankG 9` (from `gBankQ9_eq : gBankQ9 = buildGuardFeeBank 9`, and `G9_32 = guardOf 9 gBankQ9`).
`cellTableV2_9_32_G`: for every `hscalar`, `(cellTableV2_9_32 hscalar).G = bankG 9`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell9_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G9_32_eq_bankG : G9_32 = bankG 9 := by
  funext s r
  unfold G9_32 guardOf bankG
  rw [gBankQ9_eq]

theorem cellTableV2_9_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L9_32) :
    (cellTableV2_9_32 hscalar).G = bankG 9 :=
  G9_32_eq_bankG

#print axioms G9_32_eq_bankG
#print axioms cellTableV2_9_32_G
end
end Uniform2754.ChainDetailed.Product.Cell9_32
