import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell19_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(19, 16)` is the bank table.
Statement first. `G19_16_eq_bankG : G19_16 = bankG 19` (from `gBankQ19_eq : gBankQ19 = buildGuardFeeBank 19`, and `G19_16 = guardOf 19 gBankQ19`).
`cellTableV2_19_16_G`: for every `hscalar`, `(cellTableV2_19_16 hscalar).G = bankG 19`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell19_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G19_16_eq_bankG : G19_16 = bankG 19 := by
  funext s r
  unfold G19_16 guardOf bankG
  rw [gBankQ19_eq]

theorem cellTableV2_19_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L19_16) :
    (cellTableV2_19_16 hscalar).G = bankG 19 :=
  G19_16_eq_bankG

#print axioms G19_16_eq_bankG
#print axioms cellTableV2_19_16_G
end
end Uniform2754.ChainDetailed.Product.Cell19_16
