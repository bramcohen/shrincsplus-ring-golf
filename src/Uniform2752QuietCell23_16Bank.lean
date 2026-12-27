import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell23_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(23, 16)` is the bank table.
Statement first. `G23_16_eq_bankG : G23_16 = bankG 23` (from `gBankQ23_eq : gBankQ23 = buildGuardFeeBank 23`, and `G23_16 = guardOf 23 gBankQ23`).
`cellTableV2_23_16_G`: for every `hscalar`, `(cellTableV2_23_16 hscalar).G = bankG 23`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell23_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G23_16_eq_bankG : G23_16 = bankG 23 := by
  funext s r
  unfold G23_16 guardOf bankG
  rw [gBankQ23_eq]

theorem cellTableV2_23_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L23_16) :
    (cellTableV2_23_16 hscalar).G = bankG 23 :=
  G23_16_eq_bankG

#print axioms G23_16_eq_bankG
#print axioms cellTableV2_23_16_G
end
end Uniform2754.ChainDetailed.Product.Cell23_16
