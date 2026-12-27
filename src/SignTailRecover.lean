import SignOwnerReturned
import VerifierSiblingFields

/-! Statement and proofs; built by the lead before landing.

Every slot of a typed path with sources is the path field of the sibling of one signer source, a
top, a lower or an owner node of the same slot. When the low 120 bits of the verifier's current
node agree with that sibling modulo the slot modulus, the verifier recovers exactly the sibling
from the path field, and the reconstructed low part passes the verifier's guard of the slot. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
open Lower (Pairs)
open PathWire (profile)
set_option autoImplicit false

theorem slot_recover {p : Place} {a : BitVec 256} {old d s : MachineState}
    (f : Records p a old d s) {r : Nat} {ps : Pairs} {path : OwnerCodec.Path (profile p)}
    (src : f.Sources r ps path) (i : Fin 36) (current : Nat) :
    ∃ x, f.prior.earlier.Source r ps i x ∧ ∃ small : value x.1 x.2 < 131 * 2^120,
      path i = Wire.pathField (profile p) i (value x.1 x.2) small ∧
      (current % 2^120 % Wire.pathMod (profile p) i =
          value x.1 x.2 % 2^120 % Wire.pathMod (profile p) i →
        Verifier.recover (Wire.pathMod (profile p) i) (path i).val current = value x.1 x.2 ∧
        Verifier.Sibling.Good (Wire.pathMod (profile p) i) (path i).val current) := by
  obtain ⟨x, hx, small, eq⟩ := src i
  refine ⟨x, hx, small, eq, fun label => ?_⟩
  rw [eq]
  exact ⟨Wire.recover_pathField (profile p) i small label,
    Verifier.Sibling.matched (profile p) i small label⟩

#print axioms slot_recover
end Alias29.U2752.Signer.Scan.Attached.Route.Records
