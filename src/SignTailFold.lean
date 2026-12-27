import SignTailChildren
import VerifierPathFoldModel

/-! Statement and proofs; built by the lead before landing.

For the signature of a signer tail, the path fold of the verifier accepts the slot `i` at a current
node `x` and takes as the two children the ordered pair of the current node and of the value of the
signer source of the slot, as soon as the low 120 bits of `x` agree with that value modulo the
modulus of the slot. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
open Lower (Pairs)
open PathWire (profile)
set_option autoImplicit false

theorem fold_child {p : Place} {a' : BitVec 256} {old d s : MachineState}
    (f : Records p a' old d s) {r : Nat} {ps : Pairs} {sig : Wire.Sig2752 (profile p)}
    (src : f.Sources r ps sig.path) (i : Fin 36) {y : Word × Word}
    (hy : f.prior.earlier.Source r ps i y) (dir : Word) (x : BitVec 128)
    (label : x.toNat % 2^120 % Wire.pathMod (profile p) i =
      value y.1 y.2 % 2^120 % Wire.pathMod (profile p) i) :
    Verifier.PathFold.valid sig i x ∧
      Verifier.PathFold.children sig i dir x =
        Verifier.Last.ordered dir x (BitVec.ofNat 128 (value y.1 y.2)) := by
  obtain ⟨rec, good⟩ := child_recover f src i hy x.toNat label
  refine ⟨good, ?_⟩
  unfold Verifier.PathFold.children
  rw [rec]

#print axioms fold_child
end Alias29.U2752.Signer.Scan.Attached.Route.Records
