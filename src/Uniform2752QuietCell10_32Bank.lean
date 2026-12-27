import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell10_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(10, 32)` is the bank table.
Statement first. `G10_32_eq_bankG : G10_32 = bankG 10` (from `gBankQ10_eq : gBankQ10 = buildGuardFeeBank 10`, and `G10_32 = guardOf 10 gBankQ10`).
`cellTableV2_10_32_G`: for every `hscalar`, `(cellTableV2_10_32 hscalar).G = bankG 10`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell10_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G10_32_eq_bankG : G10_32 = bankG 10 := by
  funext s r
  unfold G10_32 guardOf bankG
  rw [gBankQ10_eq]

theorem cellTableV2_10_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L10_32) :
    (cellTableV2_10_32 hscalar).G = bankG 10 :=
  G10_32_eq_bankG

#print axioms G10_32_eq_bankG
#print axioms cellTableV2_10_32_G
end
end Uniform2754.ChainDetailed.Product.Cell10_32
