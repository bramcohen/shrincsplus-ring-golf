import SignOwnerReturned
import SignTailSlots

/-! Statement and proofs; built by the lead before landing.

The repeat `j` of the owner group 0 of the verifier path, at the path address `j` of the group,
has as signer source the owner node at the strip index `count - 1 - j`, which is at most the top
of the owner climb: the owner strip of the signer is the reversed group 0. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Layer Pairs)
open PathWire (slot ownerStart ownerNode)
set_option autoImplicit false

theorem owner_group : ∀ a b : Fin 2,
    PathSlots.count a b 0 = OwnerPath.height (PathWire.owner ⟨a.val + 2 * b.val, by omega⟩) := by
  decide

theorem owner_source {p : Place} {s : MachineState} (e : OwnerCodec.Earlier p s) (r : Nat)
    (ps : Pairs) (a b : Fin 2) (hk : PathWire.profile p = ⟨a.val + 2 * b.val, by omega⟩)
    {j : Nat} (hj : j < PathSlots.count a b 0) :
    e.Source r ps ⟨PathSlots.first a b 0 + j, by
        have := PathSlots.fits_group a b 0
        omega⟩
      (ownerNode (PathWire.profile p) r ps s (PathSlots.count a b 0 - 1 - j)) := by
  have rev := PathWire.owner_reversed a b
  have tot := PathWire.total ⟨a.val + 2 * b.val, by omega⟩
  have grp := owner_group a b
  unfold OwnerPath.height at tot grp
  rw [← hk] at rev tot grp
  have fit := PathSlots.fits_group a b 0
  have hq : PathSlots.count a b 0 - 1 - j ≤ OwnerPath.top (PathWire.owner (OwnerCodec.key p)) := by
    change _ ≤ OwnerPath.top (PathWire.owner (PathWire.profile p))
    omega
  refine .inr (.inr ⟨_, hq, ?_, rfl⟩)
  apply Fin.ext
  change 35 - (ownerStart (PathWire.profile p) + (PathSlots.count a b 0 - 1 - j)) =
    PathSlots.first a b 0 + j
  omega

#print axioms owner_source
end Alias29.U2752.Signer.Scan
