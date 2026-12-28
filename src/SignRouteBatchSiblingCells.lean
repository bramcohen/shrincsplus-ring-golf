import SignRouteBatchRootCells
import SignRouteBatchCells

/-! Statement and proofs; built by the lead before landing.

The siblings of the selected words of the trail built by `observedPair` are cells at every index up to
the depth as soon as they are cells below the depth: at the depth the sibling is a root word, an
entry. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Pairs children Cell)
open Stores.UpperOffer (Entry)
set_option autoImplicit false

variable {l : Layer} {p : Place} {t : MachineState} {a b : Word}

theorem sibling_cells_of_descendants (ea : Entry a) (eb : Entry b)
    (below : ∀ j, j < depth p l →
      Cell (Lower.sibling (lower l) (row p l) j (observedPair p l t a b))) :
    ∀ j, j ≤ depth p l →
      Cell (Lower.sibling (lower l) (row p l) j (observedPair p l t a b)) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le hj with lt | eq
  · exact below j lt
  · rw [eq]
    exact (root_cells (p := p) (l := l) (d := t) ea eb).2

#print axioms sibling_cells_of_descendants
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
