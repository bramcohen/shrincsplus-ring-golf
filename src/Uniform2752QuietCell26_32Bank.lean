import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell26_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(26, 32)` is the bank table.
Statement first. `G26_32_eq_bankG : G26_32 = bankG 26` (from `gBankQ26_eq : gBankQ26 = buildGuardFeeBank 26`, and `G26_32 = guardOf 26 gBankQ26`).
`cellTableV2_26_32_G`: for every `hscalar`, `(cellTableV2_26_32 hscalar).G = bankG 26`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell26_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G26_32_eq_bankG : G26_32 = bankG 26 := by
  funext s r
  unfold G26_32 guardOf bankG
  rw [gBankQ26_eq]

theorem cellTableV2_26_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L26_32) :
    (cellTableV2_26_32 hscalar).G = bankG 26 :=
  G26_32_eq_bankG

#print axioms G26_32_eq_bankG
#print axioms cellTableV2_26_32_G
end
end Uniform2754.ChainDetailed.Product.Cell26_32
