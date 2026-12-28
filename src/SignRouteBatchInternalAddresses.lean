import SignRouteBatchRootAddress
import SignRouteBatchCells

/-! Statement and proofs; built by the lead before landing.

The selected words at the indices 1 up to the depth of the trail built by `observedPair` are at
least 0xc0000 as soon as the ones strictly below the depth are: the selected word at the depth is a
root word, handled by `root_chosen_low`. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Pairs children Cell)
open Stores.UpperOffer (Entry)
set_option autoImplicit false

variable {l : Layer} {p : Place} {t : MachineState} {a b : Word}

theorem internal_addresses_of_descendants (ea : Entry a) (eb : Entry b)
    (inner : ∀ i, i + 1 < depth p l →
      0xc0000 ≤ (Lower.chosen (lower l) (row p l) (i+1) (observedPair p l t a b)).toNat) :
    ∀ i, i < depth p l →
      0xc0000 ≤ (Lower.chosen (lower l) (row p l) (i+1) (observedPair p l t a b)).toNat := by
  intro i hi
  by_cases hd : i + 1 = depth p l
  · rw [hd]
    exact root_chosen_low (p := p) (l := l) (d := t) ea eb
  · exact inner i (by omega)

#print axioms internal_addresses_of_descendants
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
