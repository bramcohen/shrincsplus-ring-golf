import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell20_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(20, 32)` is the bank table.
Statement first. `G20_32_eq_bankG : G20_32 = bankG 20` (from `gBankQ20_eq : gBankQ20 = buildGuardFeeBank 20`, and `G20_32 = guardOf 20 gBankQ20`).
`cellTableV2_20_32_G`: for every `hscalar`, `(cellTableV2_20_32 hscalar).G = bankG 20`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell20_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G20_32_eq_bankG : G20_32 = bankG 20 := by
  funext s r
  unfold G20_32 guardOf bankG
  rw [gBankQ20_eq]

theorem cellTableV2_20_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L20_32) :
    (cellTableV2_20_32 hscalar).G = bankG 20 :=
  G20_32_eq_bankG

#print axioms G20_32_eq_bankG
#print axioms cellTableV2_20_32_G
end
end Uniform2754.ChainDetailed.Product.Cell20_32
