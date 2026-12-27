import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell15_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(15, 16)` is the bank table.
Statement first. `G15_16_eq_bankG : G15_16 = bankG 15` (from `gBankQ15_eq : gBankQ15 = buildGuardFeeBank 15`, and `G15_16 = guardOf 15 gBankQ15`).
`cellTableV2_15_16_G`: for every `hscalar`, `(cellTableV2_15_16 hscalar).G = bankG 15`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell15_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G15_16_eq_bankG : G15_16 = bankG 15 := by
  funext s r
  unfold G15_16 guardOf bankG
  rw [gBankQ15_eq]

theorem cellTableV2_15_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L15_16) :
    (cellTableV2_15_16 hscalar).G = bankG 15 :=
  G15_16_eq_bankG

#print axioms G15_16_eq_bankG
#print axioms cellTableV2_15_16_G
end
end Uniform2754.ChainDetailed.Product.Cell15_16
