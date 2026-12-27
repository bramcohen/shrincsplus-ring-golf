import Uniform2752QuietHGVFinal
import Uniform2752FinalPModelRecurV2

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `modelRecurV2` with the guard hypotheses discharged by the bank.
Statement first. `bankG q s r = guardNumWith q (buildGuardFeeBank q) s r / guardDen q s`.
`bankG_nonneg`: `0 ≤ bankG q s r`. `modelRecurV2_bank`: for `k`, `q`, `Oe : ExactOffers` with `OffersOK q Oe`,
`Product.Model q (roundOffers Oe) (bankG q) (CstPhysV2 k q Oe)`, with no `hG0` and no `hGV2` hypothesis
(`hG0` is `bankG_nonneg`, `hGV2` is `hGV2_final`).
The hypotheses are jointly satisfiable (`OffersOK` holds for the zero offers). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
noncomputable section

def bankG (q : ℕ) (s : Mix.State) (r : ℕ) : ℚ :=
  (CellCommon.guardNumWith q (CellCommon.buildGuardFeeBank q) s r : ℚ) / CellCommon.guardDen q s

theorem bankG_nonneg (q : ℕ) (s : Mix.State) (r : ℕ) : 0 ≤ bankG q s r := by
  unfold bankG
  positivity

theorem modelRecurV2_bank (k : Fin 3) (q : ℕ) (Oe : ExactOffers) (hO : OffersOK q Oe) :
    Model q (roundOffers Oe) (bankG q) (CstPhysV2 k q Oe) :=
  modelRecurV2 k q Oe hO (bankG q) (fun s _ r _ => bankG_nonneg q s r)
    (hGV2_final k q (bankG q) (fun s _ r _ => le_rfl))

#print axioms modelRecurV2_bank
end
end Uniform2754.ChainDetailed.Product
