import SignLogImage2752
import SignIssueWire2752
import Alias29ColumnContest

/-! The generated-key premise for the fifteen-slot signer.
See SignLogCapIssue2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv OracleComp
open Alias29.Contest (machinePrograms)
open Signer.IssueWire (wire accepts)
set_option autoImplicit false

def Statement : Prop :=
  ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey),
    (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk →
    Issued.Signing sub wire h sk m (Issued.SplitSalt.ask m) (accepts h m pk) (2^25) 15

theorem parsed (cert : Statement) {h : Hash} {sk : SecretKey} {m : Message}
    {pk : PublicKey} {buf : Bytes sub.sizes.signature}
    (key : (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk)
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf) :
    Issued.Parsed wire h (Issued.SplitSalt.ask m) (accepts h m pk) buf := by
  apply (cert h sk m pk key).parsed
  simpa only [machinePrograms,evalWithAnswerFn_map] using out

theorem verified (cert : Statement) {C : Nat}
    (cycles : sub.VerificationCycles C) (room : C < CYCLE_LIMIT) :
    ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey) (buf : Bytes sub.sizes.signature),
      (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (sub.run .sign (sk,m))).output = some buf →
      (evalWithAnswerFn h (sub.run .verify (m,pk,buf))).output.isSome = true :=
  Issued.verify_sign (s := sub) wire Issued.SplitSalt.ask accepts cert
    Signer.IssueWire.verify cycles room

#print axioms parsed
#print axioms verified
end Alias29.U2752.SignerLog.CapIssue
