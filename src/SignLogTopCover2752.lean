import SignLogTopIssuance2752
import SignLogRetainedPaidVisit2752
import SignLogRetainedPaidProgress2752

/-! See docs/reduction/AltStoppedBankedConsumers2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Top (root scanFull)
open SignerLog (sub)
open Signer.TopTokens (mark)
open SignerLog.Scan.TargetStages (OwnerStartup Started startup visit)
open SignerLog.Scan.TargetStages.Retry.A5 (SelectedKept OpenPaidLaunch selectedKeptOfOpen)
open Uniform2752.GiveUp.Phys.LogCapTail (CapActualCover)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

theorem actualCoverOfTopTrace
    (selected : ∀ {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node}
        {tree : MachineState},
      Returned sk m h p tree → evalWithAnswerFn h (root scanFull sk) = some p →
      OwnerStartup sk m h → Started sk m h (evalWithAnswerFn h (startup sk m)) →
      SelectedKept (tailEntry sk m) tree (evalWithAnswerFn h (startup sk m)) h (mark p)) :
    ∀ sk m, CapActualCover sub visit sk m := by
  intro sk m
  apply CapActualCover.ofStopped
  intro h p pair miss
  obtain ⟨_, ret⟩ := top_trace_returned sk m h p pair
  exact ret.stopsOfPaid pair (fun front start => paidOfSelectedKept
    (selected ret pair front start) start) miss

theorem actualCoverOfOpenPaidLaunch (supply : OpenPaidLaunch) :
    ∀ sk m, CapActualCover sub visit sk m :=
  actualCoverOfTopTrace (fun ret pair front start =>
    selectedKeptOfOpen supply _ _ _ _ _ pair ret front start)

#print axioms actualCoverOfTopTrace
#print axioms actualCoverOfOpenPaidLaunch
end Alias29.U2752.LogCap.BootProof

namespace Alias29.U2752.SignerLog.CapIssue
open Scan.TargetStages.Retry.A5 (OpenPaidLaunch paidIssueOfOpen)
set_option autoImplicit false

theorem statementOfTopTraceOfPaid (paid : PaidIssue) : Statement :=
  statementOfTopTrace (fun ret pair => signingOfReturnedOfPath paid ret pair)

theorem statementOfOpenPaidLaunch (supply : OpenPaidLaunch) : Statement :=
  statementOfTopTraceOfPaid (paidIssueOfOpen supply)

#print axioms statementOfTopTraceOfPaid
#print axioms statementOfOpenPaidLaunch
end Alias29.U2752.SignerLog.CapIssue
