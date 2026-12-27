import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell16_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(16, 16)` is the bank table.
Statement first. `G16_16_eq_bankG : G16_16 = bankG 16` (from `gBankQ16_eq : gBankQ16 = buildGuardFeeBank 16`, and `G16_16 = guardOf 16 gBankQ16`).
`cellTableV2_16_16_G`: for every `hscalar`, `(cellTableV2_16_16 hscalar).G = bankG 16`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell16_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G16_16_eq_bankG : G16_16 = bankG 16 := by
  funext s r
  unfold G16_16 guardOf bankG
  rw [gBankQ16_eq]

theorem cellTableV2_16_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L16_16) :
    (cellTableV2_16_16 hscalar).G = bankG 16 :=
  G16_16_eq_bankG

#print axioms G16_16_eq_bankG
#print axioms cellTableV2_16_16_G
end
end Uniform2754.ChainDetailed.Product.Cell16_16
