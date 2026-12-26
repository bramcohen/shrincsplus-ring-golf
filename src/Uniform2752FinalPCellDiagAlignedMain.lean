import Uniform2752FinalPCellDiagAligned
import Uniform2754SmallPanelComplete

/-!
Statement and proofs; built by the lead before landing.

Statement first. `cellDiag_aligned_main (k : Fin 3) (i : Fin 28) :
(actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) <=
Load.unitCap k * expectation (i.val+1) (Event.width k) (fun r => (Mean.v (Event.width k) (i.val+1) r : Q)/ChainGuard.U) / 2`
in namespace `Uniform2754.ChainDetailed`: `cellDiag_aligned_store` with its hypothesis `ok : Checks store` discharged by
`Uniform2754.Small.Panel.allPages : ChainDetailed.Checks Page.Dataset.store` (Uniform2754SmallPanelComplete 51). No hypothesis is left.

Adapted from Uniform2752FinalPCellDiagAligned (`cellDiag_aligned_store`); changes: the single argument `ok` is supplied by `allPages`. No numeric input.
Joint satisfiability: closed theorem (both inputs are landed theorems).
-/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Contacts Batch ChainCompact.Page.Dataset

theorem cellDiag_aligned_main (k : Fin 3) (i : Fin 28) :
    (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤
      Load.unitCap k * expectation (i.val+1) (Event.width k)
        (fun r => (Mean.v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U) / 2 :=
  cellDiag_aligned_store _root_.Uniform2754.Small.Panel.allPages k i

#print axioms cellDiag_aligned_main
end Uniform2754.ChainDetailed
