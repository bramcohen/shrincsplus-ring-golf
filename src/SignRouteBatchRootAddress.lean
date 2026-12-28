import SignRouteBatchRootCells

/-! Statement and proofs; built by the lead before landing.

At the root of the trail built by `observedPair`, the selected word of the pair is one of the two
root words, so when both are entries of the listed outputs it lies in the list area: its value is at
least 0xc0000. This supplies the clause of `links_of_cells` for the root index. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Pairs children Cell)
open Stores.UpperOffer (Entry)
set_option autoImplicit false

variable {l : Layer} {p : Place} {d : MachineState} {a b : Word}

theorem root_chosen_low (ea : Entry a) (eb : Entry b) :
    0xc0000 ≤ (Lower.chosen (lower l) (row p l) (depth p l) (observedPair p l d a b)).toNat := by
  unfold Lower.chosen
  rw [observedPair_depth]
  by_cases hb : Lower.bit (lower l) (row p l) (depth p l) = 0
  · rw [if_pos hb]
    exact ea.1
  · rw [if_neg hb]
    exact eb.1

#print axioms root_chosen_low
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
