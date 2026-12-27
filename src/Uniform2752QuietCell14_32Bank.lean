import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell14_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(14, 32)` is the bank table.
Statement first. `G14_32_eq_bankG : G14_32 = bankG 14` (from `gBankQ14_eq : gBankQ14 = buildGuardFeeBank 14`, and `G14_32 = guardOf 14 gBankQ14`).
`cellTableV2_14_32_G`: for every `hscalar`, `(cellTableV2_14_32 hscalar).G = bankG 14`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell14_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G14_32_eq_bankG : G14_32 = bankG 14 := by
  funext s r
  unfold G14_32 guardOf bankG
  rw [gBankQ14_eq]

theorem cellTableV2_14_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L14_32) :
    (cellTableV2_14_32 hscalar).G = bankG 14 :=
  G14_32_eq_bankG

#print axioms G14_32_eq_bankG
#print axioms cellTableV2_14_32_G
end
end Uniform2754.ChainDetailed.Product.Cell14_32
