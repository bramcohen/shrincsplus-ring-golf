import SignLogS11Installed2752
import VerifierLimits2752

/-! Successful signer outputs parse and verify. See S11Outer2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv OracleComp
open Alias29.Contest (machinePrograms)
open Signer.IssueWire (wire accepts)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem installedParsed {h : Hash} {sk : SecretKey} {m : Message}
    {pk : PublicKey} {buf : Bytes sub.sizes.signature}
    (key : (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk)
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf) :
    Issued.Parsed wire h (Issued.SplitSalt.ask m) (accepts h m pk) buf :=
  parsed installedStatement key out

theorem installedVerified :
    ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey) (buf : Bytes sub.sizes.signature),
      (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (sub.run .sign (sk,m))).output = some buf →
      (evalWithAnswerFn h (sub.run .verify (m,pk,buf))).output.isSome = true :=
  verified installedStatement (C := 502029)
    (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).1
    (by decide +kernel)

#print axioms installedParsed
#print axioms installedVerified
end Alias29.U2752.SignerLog.CapIssue
