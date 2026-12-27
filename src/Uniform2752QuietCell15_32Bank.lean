import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell15_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(15, 32)` is the bank table.
Statement first. `G15_32_eq_bankG : G15_32 = bankG 15` (from `gBankQ15_eq : gBankQ15 = buildGuardFeeBank 15`, and `G15_32 = guardOf 15 gBankQ15`).
`cellTableV2_15_32_G`: for every `hscalar`, `(cellTableV2_15_32 hscalar).G = bankG 15`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell15_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G15_32_eq_bankG : G15_32 = bankG 15 := by
  funext s r
  unfold G15_32 guardOf bankG
  rw [gBankQ15_eq]

theorem cellTableV2_15_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L15_32) :
    (cellTableV2_15_32 hscalar).G = bankG 15 :=
  G15_32_eq_bankG

#print axioms G15_32_eq_bankG
#print axioms cellTableV2_15_32_G
end
end Uniform2754.ChainDetailed.Product.Cell15_32
