import SignTailChildren
import VerifierPathHandoff

/-! Statement and proofs; built by the lead before landing.

The lower-layer handoffs of the verifier use the split reconstruction at all three layers. For the
slot of a handoff of the signature of a signer tail, whose source is a node `y` of the signer, and
for a current node whose low 120 bits match `y` modulo the modulus of the slot, the low part that
the verifier checks is below `2^120` and the sibling it reconstructs is exactly the value of `y`. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
open Lower (Pairs)
open PathWire (profile)
set_option autoImplicit false

theorem handoff_sibling {p : Place} {a' : BitVec 256} {old d s : MachineState}
    (f : Records p a' old d s) {r : Nat} {ps : Pairs} {sig : Wire.Sig2752 (profile p)}
    (src : f.Sources r ps sig.path) (i : Fin 3) {y : Word × Word}
    (hy : f.prior.earlier.Source r ps (Verifier.PathBudget.handoff (profile p) i.succ) y)
    (x : BitVec 128)
    (label : x.toNat % 2^120 % Wire.pathMod (profile p) (Verifier.PathBudget.handoff (profile p) i.succ) =
      value y.1 y.2 % 2^120 % Wire.pathMod (profile p) (Verifier.PathBudget.handoff (profile p) i.succ)) :
    Verifier.PathLast.low sig i x < 2^120 ∧
      Verifier.PathLast.sibling sig i x = value y.1 y.2 := by
  obtain ⟨rec, good⟩ := child_recover f src _ hy x.toNat label
  have split := (Verifier.PathLast.moduli (profile p) i).2
  have low : Verifier.Sibling.body (Wire.pathMod (profile p) (Verifier.PathBudget.handoff (profile p) i.succ))
      (sig.path (Verifier.PathBudget.handoff (profile p) i.succ)).val x.toNat < 2^120 :=
    good.resolve_left split
  refine ⟨low, ?_⟩
  unfold Verifier.recover at rec
  rw [if_neg split] at rec
  unfold Verifier.PathLast.sibling Verifier.PathLast.low Verifier.Sibling.body
  exact rec

#print axioms handoff_sibling
end Alias29.U2752.Signer.Scan.Attached.Route.Records
