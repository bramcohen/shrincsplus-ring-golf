import Assembly2752
import VerifierTraversal

/-! §3.8. Supply both verification fields of `MachineEvidence` from
one family of fixed-hash traversals, one per verifier input. -/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp
open VerifyStages
set_option autoImplicit false

variable {s : Submission} {Salt Body : Type} {ordinary : Nat}

/-- The query is tied to the salt of the actual input buffer. Every
input needs a costed path. A parsed, covered body additionally needs
the message checkpoint and a successful halt. -/
def Verifier.Paths (s : Submission) (wire : Issued.Wire s.sizes.signature Salt Body)
    (query : Message → Salt → Query)
    (covered : Hash → Message → PublicKey → Body → BitVec 256 → Prop)
    (ordinary : Nat) :=
  ∀ (h : Hash) (m : Message) (pk : PublicKey) (buf : Bytes s.sizes.signature),
    Verifier.Run (s.image .verify) h (Issued.Parsed wire h (query m) (covered h m pk) buf)
      (some (query m (wire.salt buf))) (initialState s .verify (m, pk, buf))
      VerifyPlan.candidate.blocks ordinary

/-- The signer may enforce stricter conditions than the verifier.
Only the implication from issued to covered is needed. -/
theorem Verifier.Paths.fields {wire : Issued.Wire s.sizes.signature Salt Body}
    {query : Message → Salt → Query}
    {issued covered : Hash → Message → PublicKey → Body → BitVec 256 → Prop}
    (paths : Verifier.Paths s wire query covered ordinary)
    (included : ∀ h m pk b a, issued h m pk b a → covered h m pk b a) :
    (∀ (h : Hash) (input : Input s.sizes .verify),
      Across (s.image .verify) h (initialState s .verify input) VerifyPlan.candidate.blocks ordinary) ∧
    (∀ h m pk, Issued.Verify s wire h m pk (query m) (issued h m pk)) := by
  constructor
  · rintro h ⟨m, pk, buf⟩
    exact (paths h m pk buf).project.1
  · intro h m pk buf body parse ok
    exact (paths h m pk buf).project.2 ⟨body, parse, included h m pk body _ ok⟩

/-- A direct input to `certificate_of_paths`. The signing obligations,
machine size limits and other certificate inputs are unchanged. -/
def MachineEvidence.ofTraversal {fuel slots : Nat} {prices : SignLoop.Plan}
    {registers : SignLoop.Registers} (slots_fit : slots < 2^64)
    (sign_path : SignLoop.Checked s prices registers fuel slots)
    (sign_room : prices.cycles fuel slots < CYCLE_LIMIT)
    (verify_room : ordinary ≤ 256990)
    (wire : Issued.Wire s.sizes.signature Salt Body)
    (query : Message → Salt → Query)
    (issued covered : Hash → Message → PublicKey → Body → BitVec 256 → Prop)
    (issue : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey),
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      Issued.Signing s wire h sk m (query m) (issued h m pk) fuel slots)
    (included : ∀ h m pk b a, issued h m pk b a → covered h m pk b a)
    (paths : Verifier.Paths s wire query covered ordinary) :
    MachineEvidence s Salt Body ordinary :=
  let both := paths.fields included
  ⟨fuel, slots, slots_fit, prices, registers, sign_path, sign_room, verify_room, both.1,
   wire, query, issued, issue, both.2⟩

#print axioms Verifier.Paths.fields
#print axioms MachineEvidence.ofTraversal
end Alias29.U2752
