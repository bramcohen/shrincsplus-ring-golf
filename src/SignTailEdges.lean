import SignTailFold
import SignTailChildrenEnds

/-! Statement and proofs; built by the lead before landing.

The edges of the verifier's path climb, one theorem for each group of the path: for the repeat `j`
of a lower layer group, of the owner group 0 and of the HT3 group 4, at the path address
`first + j`, the verifier path fold accepts the slot at a current node `x` and takes as children the
ordered pair of `x` and of the value of the node of the signer that the slot holds, under a matching
residue of `x` modulo the modulus of the slot. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
open Lower (Pairs)
open PathWire (profile)
set_option autoImplicit false

theorem lower_fold {p : Place} {a' : BitVec 256} {old d s : MachineState}
    (f : Records p a' old d s) {r : Nat} {ps : Pairs} {sig : Wire.Sig2752 (profile p)}
    (src : f.Sources r ps sig.path) (a b : Fin 2)
    (hk : profile p = ⟨a.val + 2 * b.val, by omega⟩) (l : Lower.Layer) {j : Nat}
    (hj : j < PathSlots.count a b (PathWire.lowerGroup l)) (dir : Word) (x : BitVec 128)
    (label : x.toNat % 2^120 % Wire.pathMod (profile p)
        ⟨PathSlots.first a b (PathWire.lowerGroup l) + j, (PathWire.slot_align a b l hj).2⟩ =
      (let y := PathWire.lowerNode p l (f.prior.earlier.pairs l) (f.prior.earlier.lowerIn l)
        (PathWire.count (profile p) l - 1 - j)
       value y.1 y.2) % 2^120 % Wire.pathMod (profile p)
        ⟨PathSlots.first a b (PathWire.lowerGroup l) + j, (PathWire.slot_align a b l hj).2⟩) :
    let y := PathWire.lowerNode p l (f.prior.earlier.pairs l) (f.prior.earlier.lowerIn l)
      (PathWire.count (profile p) l - 1 - j)
    Verifier.PathFold.valid sig
        ⟨PathSlots.first a b (PathWire.lowerGroup l) + j, (PathWire.slot_align a b l hj).2⟩ x ∧
      Verifier.PathFold.children sig
          ⟨PathSlots.first a b (PathWire.lowerGroup l) + j, (PathWire.slot_align a b l hj).2⟩
          dir x =
        Verifier.Last.ordered dir x (BitVec.ofNat 128 (value y.1 y.2)) :=
  fold_child f src _ (lower_source f.prior.earlier r ps a b hk l hj) dir x label

theorem owner_fold {p : Place} {a' : BitVec 256} {old d s : MachineState}
    (f : Records p a' old d s) {r : Nat} {ps : Pairs} {sig : Wire.Sig2752 (profile p)}
    (src : f.Sources r ps sig.path) (a b : Fin 2)
    (hk : profile p = ⟨a.val + 2 * b.val, by omega⟩) {j : Nat}
    (hj : j < PathSlots.count a b 0) (dir : Word) (x : BitVec 128)
    (label : x.toNat % 2^120 % Wire.pathMod (profile p) ⟨PathSlots.first a b 0 + j,
        owner_slot_lt a b hj⟩ =
      (let y := PathWire.ownerNode (profile p) r ps s (PathSlots.count a b 0 - 1 - j)
       value y.1 y.2) % 2^120 % Wire.pathMod (profile p) ⟨PathSlots.first a b 0 + j,
        owner_slot_lt a b hj⟩) :
    let y := PathWire.ownerNode (profile p) r ps s (PathSlots.count a b 0 - 1 - j)
    Verifier.PathFold.valid sig ⟨PathSlots.first a b 0 + j, owner_slot_lt a b hj⟩ x ∧
      Verifier.PathFold.children sig ⟨PathSlots.first a b 0 + j, owner_slot_lt a b hj⟩ dir x =
        Verifier.Last.ordered dir x (BitVec.ofNat 128 (value y.1 y.2)) :=
  fold_child f src _ (owner_source f.prior.earlier r ps a b hk hj) dir x label

theorem top_fold {p : Place} {a' : BitVec 256} {old d s : MachineState}
    (f : Records p a' old d s) {r : Nat} {ps : Pairs} {sig : Wire.Sig2752 (profile p)}
    (src : f.Sources r ps sig.path) (a b : Fin 2)
    (hk : profile p = ⟨a.val + 2 * b.val, by omega⟩) {j : Nat}
    (hj : j < PathSlots.count a b 4) (dir : Word) (x : BitVec 128)
    (label : x.toNat % 2^120 % Wire.pathMod (profile p) ⟨PathSlots.first a b 4 + j,
        top_slot_lt a b hj⟩ =
      (let y := PathWire.topNode p f.prior.earlier.topIn
          (PathWire.topCount (profile p) - 1 - j)
       value y.1 y.2) % 2^120 % Wire.pathMod (profile p) ⟨PathSlots.first a b 4 + j,
        top_slot_lt a b hj⟩) :
    let y := PathWire.topNode p f.prior.earlier.topIn (PathWire.topCount (profile p) - 1 - j)
    Verifier.PathFold.valid sig ⟨PathSlots.first a b 4 + j, top_slot_lt a b hj⟩ x ∧
      Verifier.PathFold.children sig ⟨PathSlots.first a b 4 + j, top_slot_lt a b hj⟩ dir x =
        Verifier.Last.ordered dir x (BitVec.ofNat 128 (value y.1 y.2)) :=
  fold_child f src _ (top_source f.prior.earlier r ps a b hk hj) dir x label

#print axioms lower_fold
#print axioms owner_fold
#print axioms top_fold
end Alias29.U2752.Signer.Scan.Attached.Route.Records
