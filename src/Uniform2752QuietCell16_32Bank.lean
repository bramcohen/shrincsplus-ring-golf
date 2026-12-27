import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell16_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(16, 32)` is the bank table.
Statement first. `G16_32_eq_bankG : G16_32 = bankG 16` (from `gBankQ16_eq : gBankQ16 = buildGuardFeeBank 16`, and `G16_32 = guardOf 16 gBankQ16`).
`cellTableV2_16_32_G`: for every `hscalar`, `(cellTableV2_16_32 hscalar).G = bankG 16`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell16_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G16_32_eq_bankG : G16_32 = bankG 16 := by
  funext s r
  unfold G16_32 guardOf bankG
  rw [gBankQ16_eq]

theorem cellTableV2_16_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L16_32) :
    (cellTableV2_16_32 hscalar).G = bankG 16 :=
  G16_32_eq_bankG

#print axioms G16_32_eq_bankG
#print axioms cellTableV2_16_32_G
end
end Uniform2754.ChainDetailed.Product.Cell16_32
