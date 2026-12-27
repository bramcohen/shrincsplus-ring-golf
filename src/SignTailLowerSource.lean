import SignOwnerReturned
import SignTailAlign

/-! Statement and proofs; built by the lead before landing.

The repeat `j` of a lower verifier group, at the path address `first + j`, has as signer source
the lower node of the same layer at strip index `count - 1 - j`: the signer slot of that node is
exactly this address. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Layer Pairs)
open PathWire (slot start count lowerNode)
set_option autoImplicit false

theorem lower_source {p : Place} {s : MachineState} (e : OwnerCodec.Earlier p s) (r : Nat)
    (ps : Pairs) (a b : Fin 2) (hk : PathWire.profile p = ⟨a.val + 2 * b.val, by omega⟩)
    (l : Layer) {j : Nat} (hj : j < PathSlots.count a b (PathWire.lowerGroup l)) :
    e.Source r ps ⟨PathSlots.first a b (PathWire.lowerGroup l) + j,
        (PathWire.slot_align a b l hj).2⟩
      (lowerNode p l (e.pairs l) (e.lowerIn l) (count (PathWire.profile p) l - 1 - j)) := by
  have al := (PathWire.slot_align a b l hj).1
  have fit := (PathWire.slot_align a b l hj).2
  rw [← hk] at al
  have cnt : PathSlots.count a b (PathWire.lowerGroup l) = count (PathWire.profile p) l := by
    rw [hk]
    exact (PathWire.slots_reversed a b l).2.symm
  have bound : count (PathWire.profile p) l - 1 - j < count (PathWire.profile p) l := by
    omega
  refine .inr (.inl ⟨l, _, bound, ?_, rfl⟩)
  apply Fin.ext
  change 35 - (start (PathWire.profile p) l + (count (PathWire.profile p) l - 1 - j)) =
    PathSlots.first a b (PathWire.lowerGroup l) + j
  omega

#print axioms lower_source
end Alias29.U2752.Signer.Scan
