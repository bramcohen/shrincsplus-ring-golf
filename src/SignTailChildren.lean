import SignTailRecover
import SignTailLowerSource
import SignTailOwnerSource
import SignTailTopSource

/-! Statement and proofs; built by the lead before landing.

For a typed path with sources, the verifier recovers from the path field of each slot exactly the
value of the signer source of that slot, and the reconstructed low part passes its guard, as soon as
the low 120 bits of the current node agree with that value modulo the slot modulus. The three
corollaries name the source of the slot by the group of the verifier: a lower layer, the owner
group 0 and the HT3 group 4. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
open Lower (Layer Pairs)
open PathWire (profile)
set_option autoImplicit false

theorem child_recover {p : Place} {a : BitVec 256} {old d s : MachineState}
    (f : Records p a old d s) {r : Nat} {ps : Pairs} {path : OwnerCodec.Path (profile p)}
    (src : f.Sources r ps path) (i : Fin 36) {y : Word × Word}
    (hy : f.prior.earlier.Source r ps i y) (current : Nat)
    (label : current % 2^120 % Wire.pathMod (profile p) i =
      value y.1 y.2 % 2^120 % Wire.pathMod (profile p) i) :
    Verifier.recover (Wire.pathMod (profile p) i) (path i).val current = value y.1 y.2 ∧
      Verifier.Sibling.Good (Wire.pathMod (profile p) i) (path i).val current := by
  obtain ⟨x, hx, _, _, h⟩ := slot_recover f src i current
  obtain rfl : x = y :=
    (OwnerCodec.Earlier.source_eq hx).symm.trans (OwnerCodec.Earlier.source_eq hy)
  exact h label

theorem lower_child {p : Place} {a' : BitVec 256} {old d s : MachineState}
    (f : Records p a' old d s) {r : Nat} {ps : Pairs} {path : OwnerCodec.Path (profile p)}
    (src : f.Sources r ps path) (a b : Fin 2)
    (hk : profile p = ⟨a.val + 2 * b.val, by omega⟩) (l : Lower.Layer) {j : Nat}
    (hj : j < PathSlots.count a b (PathWire.lowerGroup l)) (current : Nat)
    (label : current % 2^120 % Wire.pathMod (profile p) ⟨PathSlots.first a b (PathWire.lowerGroup l) + j,
        (PathWire.slot_align a b l hj).2⟩ =
      (let y := PathWire.lowerNode p l (f.prior.earlier.pairs l) (f.prior.earlier.lowerIn l)
        (PathWire.count (profile p) l - 1 - j)
       value y.1 y.2) % 2^120 % Wire.pathMod (profile p) ⟨PathSlots.first a b (PathWire.lowerGroup l) + j,
        (PathWire.slot_align a b l hj).2⟩) :
    let y := PathWire.lowerNode p l (f.prior.earlier.pairs l) (f.prior.earlier.lowerIn l)
      (PathWire.count (profile p) l - 1 - j)
    Verifier.recover (Wire.pathMod (profile p) ⟨PathSlots.first a b (PathWire.lowerGroup l) + j,
        (PathWire.slot_align a b l hj).2⟩)
      (path ⟨PathSlots.first a b (PathWire.lowerGroup l) + j, (PathWire.slot_align a b l hj).2⟩).val
      current = value y.1 y.2 :=
  (child_recover f src _ (lower_source f.prior.earlier r ps a b hk l hj) current label).1

#print axioms child_recover
#print axioms lower_child
end Alias29.U2752.Signer.Scan.Attached.Route.Records
