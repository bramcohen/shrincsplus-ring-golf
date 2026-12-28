import SignRouteBatchLists
import SignRouteBatchFollow

/-! Statement and proofs; built by the lead before landing.

At the root of the trail built by `observedPair`, the selected word and its sibling are the two root
words of the pair, in the order given by the route bit. Both are entries of the listed outputs, and
an entry is a cell. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Pairs children Cell)
open Stores.UpperOffer (Entry)
set_option autoImplicit false

variable {l : Layer} {p : Place} {d : MachineState} {a b : Word}

theorem entry_cell {x : Word} (e : Entry x) : Cell x := by
  obtain ⟨lo,hi,al⟩ := e
  exact ⟨by omega,by omega,al⟩

theorem root_cells (ea : Entry a) (eb : Entry b) :
    Cell (Lower.chosen (lower l) (row p l) (depth p l) (observedPair p l d a b)) ∧
    Cell (Lower.sibling (lower l) (row p l) (depth p l) (observedPair p l d a b)) := by
  unfold Lower.chosen Lower.sibling
  rw [observedPair_depth]
  by_cases hb : Lower.bit (lower l) (row p l) (depth p l) = 0
  · rw [if_pos hb, if_pos hb]
    exact ⟨entry_cell ea,entry_cell eb⟩
  · rw [if_neg hb, if_neg hb]
    exact ⟨entry_cell eb,entry_cell ea⟩

#print axioms entry_cell
#print axioms root_cells
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
