import SignLogRetainedIssueBoot2752
import SignLogRetainedPayment2752
import SignLogRetainedIssueCore2752

/-! See SignLogRetainedIssue2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.Contest
open Alias29.U2752.LogCap
open Signer.IssueWire (wire accepts)
open SignerLog.History (im)
open Signer.TopTokens (mark)
open SignerLog.Scan.TargetStages (OwnerStartup startup Started tailLoaded)
open SignerLog.Scan.TargetStages.Retry
open Uniform2752.Loop (nonce_index)
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node} {tree : MachineState}

theorem loopKept (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some p)
    (front : OwnerStartup sk m h) (start : Started sk m h (evalWithAnswerFn h (startup sk m))) :
    Issued.Loop sub wire h (Issued.SplitSalt.ask m) (accepts h m (packetKey h p))
      (readyKept (tailEntry sk m) tree h (mark p)) (2^25) 15 :=
  loopKeptOfPath (fun {_} paid => paid.issuePath) ret pair front start

theorem signingOfReturned (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some p) :
    Issued.Signing sub wire h sk m (Issued.SplitSalt.ask m) (accepts h m (packetKey h p))
      (2^25) 15 :=
  signingOfReturnedOfPath (fun {_} paid => paid.issuePath) ret pair

#print axioms loopKept
#print axioms signingOfReturned
end Alias29.U2752.SignerLog.CapIssue
end
