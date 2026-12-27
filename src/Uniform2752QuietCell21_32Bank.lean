import Uniform2752QuietCellBank
import Uniform2752FinalPProductCell21_32Data

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard table of Product cell `(21, 32)` is the bank table.
Statement first. `G21_32_eq_bankG : G21_32 = bankG 21` (from `gBankQ21_eq : gBankQ21 = buildGuardFeeBank 21`, and `G21_32 = guardOf 21 gBankQ21`).
`cellTableV2_21_32_G`: for every `hscalar`, `(cellTableV2_21_32 hscalar).G = bankG 21`, so `CellTableCV2.bounds_bank` applies to this table.
The hypotheses are jointly satisfiable. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell21_32
open Uniform2754.ChainDetailed.Product.CellCommon
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
noncomputable section

theorem G21_32_eq_bankG : G21_32 = bankG 21 := by
  funext s r
  unfold G21_32 guardOf bankG
  rw [gBankQ21_eq]

theorem cellTableV2_21_32_G
    (hscalar : ScalarRootBound 1 (νCell 1) (ZCell 1) L21_32) :
    (cellTableV2_21_32 hscalar).G = bankG 21 :=
  G21_32_eq_bankG

#print axioms G21_32_eq_bankG
#print axioms cellTableV2_21_32_G
end
end Uniform2754.ChainDetailed.Product.Cell21_32
