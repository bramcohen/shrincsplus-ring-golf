import SignTailChildren

/-! Statement and proofs; built by the lead before landing.

The owner group 0 and the HT3 group 4 of the verifier path: the verifier recovers from the path
field of the slot the value of the owner node at strip index `count - 1 - j`, respectively of the top
node at strip index `topCount - 1 - j`, under a matching residue of the current node. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
open Lower (Pairs)
open PathWire (profile)
set_option autoImplicit false

theorem owner_slot_lt (a b : Fin 2) {j : Nat} (hj : j < PathSlots.count a b 0) :
    PathSlots.first a b 0 + j < 36 := by
  have := PathSlots.fits_group a b 0
  omega

theorem top_slot_lt (a b : Fin 2) {j : Nat} (hj : j < PathSlots.count a b 4) :
    PathSlots.first a b 4 + j < 36 := by
  have := PathSlots.fits_group a b 4
  omega

theorem owner_child {p : Place} {a' : BitVec 256} {old d s : MachineState}
    (f : Records p a' old d s) {r : Nat} {ps : Pairs} {path : OwnerCodec.Path (profile p)}
    (src : f.Sources r ps path) (a b : Fin 2)
    (hk : profile p = ⟨a.val + 2 * b.val, by omega⟩) {j : Nat}
    (hj : j < PathSlots.count a b 0) (current : Nat)
    (label : current % 2^120 % Wire.pathMod (profile p) ⟨PathSlots.first a b 0 + j,
        owner_slot_lt a b hj⟩ =
      (let y := PathWire.ownerNode (profile p) r ps s (PathSlots.count a b 0 - 1 - j)
       value y.1 y.2) % 2^120 % Wire.pathMod (profile p) ⟨PathSlots.first a b 0 + j,
        owner_slot_lt a b hj⟩) :
    let y := PathWire.ownerNode (profile p) r ps s (PathSlots.count a b 0 - 1 - j)
    Verifier.recover (Wire.pathMod (profile p) ⟨PathSlots.first a b 0 + j, owner_slot_lt a b hj⟩)
      (path ⟨PathSlots.first a b 0 + j, owner_slot_lt a b hj⟩).val current = value y.1 y.2 :=
  (child_recover f src _ (owner_source f.prior.earlier r ps a b hk hj) current label).1

theorem top_child {p : Place} {a' : BitVec 256} {old d s : MachineState}
    (f : Records p a' old d s) {r : Nat} {ps : Pairs} {path : OwnerCodec.Path (profile p)}
    (src : f.Sources r ps path) (a b : Fin 2)
    (hk : profile p = ⟨a.val + 2 * b.val, by omega⟩) {j : Nat}
    (hj : j < PathSlots.count a b 4) (current : Nat)
    (label : current % 2^120 % Wire.pathMod (profile p) ⟨PathSlots.first a b 4 + j,
        top_slot_lt a b hj⟩ =
      (let y := PathWire.topNode p f.prior.earlier.topIn
          (PathWire.topCount (profile p) - 1 - j)
       value y.1 y.2) % 2^120 % Wire.pathMod (profile p) ⟨PathSlots.first a b 4 + j,
        top_slot_lt a b hj⟩) :
    let y := PathWire.topNode p f.prior.earlier.topIn (PathWire.topCount (profile p) - 1 - j)
    Verifier.recover (Wire.pathMod (profile p) ⟨PathSlots.first a b 4 + j, top_slot_lt a b hj⟩)
      (path ⟨PathSlots.first a b 4 + j, top_slot_lt a b hj⟩).val current = value y.1 y.2 :=
  (child_recover f src _ (top_source f.prior.earlier r ps a b hk hj) current label).1

#print axioms owner_child
#print axioms top_child
end Alias29.U2752.Signer.Scan.Attached.Route.Records
