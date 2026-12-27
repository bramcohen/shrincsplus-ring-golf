import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell23_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(23, 32)` is the bank table.
Statement first. `G23_32_eq_bankG : G23_32 = bankG 23` (from `gBankQ23_eq : gBankQ23 = buildGuardFeeBank 23`, and `G23_32 = guardOf 23 gBankQ23`).
`cellTableV2_23_32_G`: for every `hscalar`, `(cellTableV2_23_32 hscalar).G = bankG 23`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell23_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G23_32_eq_bankG : G23_32 = bankG 23 := by
  funext s r
  unfold G23_32 guardOf bankG
  rw [gBankQ23_eq]

theorem cellTableV2_23_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L23_32) :
    (cellTableV2_23_32 hscalar).G = bankG 23 :=
  G23_32_eq_bankG

#print axioms G23_32_eq_bankG
#print axioms cellTableV2_23_32_G
end
end Uniform2754.ChainDetailed.Product.Cell23_32
