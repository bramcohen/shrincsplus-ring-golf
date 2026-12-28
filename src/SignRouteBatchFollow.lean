import SignRouteBatchBridge

/-! Statement and proofs; built by the lead before landing.

The two root words of a lower pair determine the whole sequence of pairs that the machine visits on
the selected path: each next pair is the pair of child pointers stored at the selected word of the
previous one. Indexed by the depth of the visit, this sequence is the pair sequence of a trail,
and the trail conditions reduce to bounds on the selected words and their siblings. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Pairs children Cell)
set_option autoImplicit false

variable {l : Layer} {p : Place} {d : MachineState} {a b : Word} {j : Nat}

/-- Number the pairs in the order in which the machine visits them. -/
def followPair (p : Place) (l : Layer) (d : MachineState) (a b : Word) : Nat → Word × Word
  | 0 => (a,b)
  | i+1 =>
    let pair := followPair p l d a b i
    children d (if Lower.bit (lower l) (row p l) (depth p l - i) = 0 then pair.1 else pair.2)

/-- Index by the depth of the pair on the selected path. -/
def observedPair (p : Place) (l : Layer) (d : MachineState) (a b : Word) : Pairs :=
  fun j => followPair p l d a b (depth p l - j)

theorem observedPair_depth : observedPair p l d a b (depth p l) = (a,b) := by
  simp only [observedPair,Nat.sub_self,followPair]

theorem observedPair_next (hj : j < depth p l) :
    children d (Lower.chosen (lower l) (row p l) (j+1) (observedPair p l d a b)) =
      observedPair p l d a b j := by
  have step : depth p l - j = depth p l - (j+1) + 1 := by omega
  change _ = followPair p l d a b (depth p l - j)
  rw [step,followPair,show depth p l - (depth p l - (j+1)) = j+1 by omega]
  rfl

/-- The pair sequence is a trail as soon as every selected word and every sibling is a cell, and
the selected words at the indices 1 up to the depth, the root index included and index 0 left out,
lie in the list area. -/
theorem links_of_cells
    (child : ∀ j, j ≤ depth p l → Cell (Lower.chosen (lower l) (row p l) j (observedPair p l d a b)))
    (other : ∀ j, j ≤ depth p l → Cell (Lower.sibling (lower l) (row p l) j (observedPair p l d a b)))
    (lists : ∀ i, i < depth p l →
      0xc0000 ≤ (Lower.chosen (lower l) (row p l) (i+1) (observedPair p l d a b)).toNat) :
    Links p l d a b :=
  ⟨observedPair p l d a b,
    by rw [observedPair_depth],by rw [observedPair_depth],
    ⟨child,other,fun j hj => observedPair_next hj⟩,lists⟩

#print axioms observedPair_depth
#print axioms observedPair_next
#print axioms links_of_cells
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
