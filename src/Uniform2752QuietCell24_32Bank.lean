import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell24_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(24, 32)` is the bank table.
Statement first. `G24_32_eq_bankG : G24_32 = bankG 24` (from `gBankQ24_eq : gBankQ24 = buildGuardFeeBank 24`, and `G24_32 = guardOf 24 gBankQ24`).
`cellTableV2_24_32_G`: for every `hscalar`, `(cellTableV2_24_32 hscalar).G = bankG 24`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell24_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G24_32_eq_bankG : G24_32 = bankG 24 := by
  funext s r
  unfold G24_32 guardOf bankG
  rw [gBankQ24_eq]

theorem cellTableV2_24_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L24_32) :
    (cellTableV2_24_32 hscalar).G = bankG 24 :=
  G24_32_eq_bankG

#print axioms G24_32_eq_bankG
#print axioms cellTableV2_24_32_G
end
end Uniform2754.ChainDetailed.Product.Cell24_32
