import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell27_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(27, 16)` is the bank table.
Statement first. `G27_16_eq_bankG : G27_16 = bankG 27` (from `gBankQ27_eq : gBankQ27 = buildGuardFeeBank 27`, and `G27_16 = guardOf 27 gBankQ27`).
`cellTableV2_27_16_G`: for every `hscalar`, `(cellTableV2_27_16 hscalar).G = bankG 27`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell27_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G27_16_eq_bankG : G27_16 = bankG 27 := by
  funext s r
  unfold G27_16 guardOf bankG
  rw [gBankQ27_eq]

theorem cellTableV2_27_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L27_16) :
    (cellTableV2_27_16 hscalar).G = bankG 27 :=
  G27_16_eq_bankG

#print axioms G27_16_eq_bankG
#print axioms cellTableV2_27_16_G
end
end Uniform2754.ChainDetailed.Product.Cell27_16
