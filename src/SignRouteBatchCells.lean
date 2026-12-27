import SignRouteBatchFollow

/-! Statement and proofs; built by the lead before landing.

The links required by the finish of the batch follow from the bounds on the selected words. For
every output pair of the root combination, the trail built from its two words by `observedPair` is a
trail as soon as the selected words and their siblings are cells and the selected words below the
root lie in the list area. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Pairs children Cell)
open TopBatch (w survivors Items)
set_option autoImplicit false

variable {l : Layer} {p : Place} {h : Hash} {g : HT3.Loop.Layout} {m : Nat} {xs : List Nat}
  {s : MachineState}

theorem linked_of_cells
    (cells : ∀ {t vs n c}, Last h l g m s t vs n c → ∀ y ∈ survivors vs, ∀ x ∈ xs,
      (∀ j, j ≤ depth p l →
        Cell (Lower.chosen (lower l) (row p l) j (observedPair p l t (w y) (w x)))) ∧
      (∀ j, j ≤ depth p l →
        Cell (Lower.sibling (lower l) (row p l) j (observedPair p l t (w y) (w x)))) ∧
      (∀ i, i < depth p l →
        0xc0000 ≤ (Lower.chosen (lower l) (row p l) (i+1)
          (observedPair p l t (w y) (w x))).toNat)) :
    Linked h p l g m xs s := by
  intro t vs n c out y hy x hx
  obtain ⟨child,other,lists⟩ := cells out y hy x hx
  exact links_of_cells child other lists

#print axioms linked_of_cells
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
