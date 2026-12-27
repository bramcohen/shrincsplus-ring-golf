import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell21_16Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(21, 16)` is the bank table.
Statement first. `G21_16_eq_bankG : G21_16 = bankG 21` (from `gBankQ21_eq : gBankQ21 = buildGuardFeeBank 21`, and `G21_16 = guardOf 21 gBankQ21`).
`cellTableV2_21_16_G`: for every `hscalar`, `(cellTableV2_21_16 hscalar).G = bankG 21`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell21_16
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G21_16_eq_bankG : G21_16 = bankG 21 := by
  funext s r
  unfold G21_16 guardOf bankG
  rw [gBankQ21_eq]

theorem cellTableV2_21_16_G
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L21_16) :
    (cellTableV2_21_16 hscalar).G = bankG 21 :=
  G21_16_eq_bankG

#print axioms G21_16_eq_bankG
#print axioms cellTableV2_21_16_G
end
end Uniform2754.ChainDetailed.Product.Cell21_16
