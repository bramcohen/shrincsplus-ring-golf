import Uniform2752QuietModelBank
import Uniform2752FinalPProductCellTableCV2

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the version-2 cell table bounds with the model clause supplied by the guard bank.
Statement first. `CellTableCV2.bounds_bank`: for `T : CellTableCV2 k i` whose receipt guard table is the bank,
`T.G = Product.bankG T.q`, the three bounds of `CellTableCV2.bounds` hold without its model hypothesis `M`
(only `hfeeAt` and `rootCost` remain): `tableRead Load.linearFee k i ≤ repairRate k i + Load.unitCap k * meanRoot`, the same for
`Draw2754P.trueDirectFee` with `feeRoot`, and `rd k i Draw2754P.ordDiag ≤ Load.unitCap k * diagRoot`, where the roots are those of
`T.toC.toData hfeeAt M rootCost` for `M := modelRecurV2_bank k T.q T.Oe T.hOe` (transported along `T.G = bankG T.q`).
The hypotheses are jointly satisfiable as in `CellTableCV2.bounds`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section

variable {k : Fin 3} {i : Fin 28}

theorem CellTableCV2.model_bank (T : CellTableCV2 k i)
    (hG : T.G = Uniform2754.ChainDetailed.Product.bankG T.q) :
    Uniform2754.ChainDetailed.Product.Model T.q
      (Uniform2754.ChainDetailed.Product.roundOffers T.Oe) T.G
      (Uniform2754.ChainDetailed.Product.CstPhysV2 k T.q T.Oe) := by
  rw [hG]
  exact Uniform2754.ChainDetailed.Product.modelRecurV2_bank k T.q T.Oe T.hOe

theorem CellTableCV2.bounds_bank (T : CellTableCV2 k i)
    (hG : T.G = Uniform2754.ChainDetailed.Product.bankG T.q)
    (hfeeAt : ∀ θ : ℚ, 0 ≤ θ → rd k i (ordFeeAt θ) ≤ ∑ j, T.w j * fee1 (T.ν j) (T.Z j) θ)
    (rootCost : ∀ j, T.st j → ∀ r, r ≤ 48 →
      fee1 (T.ν j) (T.Z j) (Th T.t16 r) ≤ Load.unitCap k *
        (T.sc j * Uniform2754.ChainDetailed.Product.CstPhysV2 k T.q T.Oe 0 (T.rs j) r)) :
    tableRead Load.linearFee k i ≤ repairRate k i +
      Load.unitCap k * (T.toC.toData hfeeAt (T.model_bank hG) rootCost).meanRoot ∧
    tableRead Draw2754P.trueDirectFee k i ≤ repairRate k i +
      Load.unitCap k * (T.toC.toData hfeeAt (T.model_bank hG) rootCost).feeRoot ∧
    rd k i Draw2754P.ordDiag ≤
      Load.unitCap k * (T.toC.toData hfeeAt (T.model_bank hG) rootCost).diagRoot :=
  T.bounds hfeeAt (T.model_bank hG) rootCost

#print axioms CellTableCV2.model_bank
#print axioms CellTableCV2.bounds_bank
end
end Short2755.Primary.RootGame.Alias29.Reentry
