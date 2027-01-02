import SignLogCapBridge2752
import SignLogCapIssueCaller2752
import SignLogRetainedLaunchParts2752
import SignLogRetainedSearch2752

/-! See SignLogRetainedIssue2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Issue (treeRun haltRun)
open CapIssue (Arrived SelectedAt KeptReady HaltResult packetKey)
open Uniform2752.SignRows (Stages)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Digest (Place)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

theorem legacyOpenOwnerResults : OpenOwnerResults := by
  intro x d w u y paid launch ready
  obtain ⟨z,a,b,f,rows⟩ := firstSeeksWithRows launch ready
  have tail := Live.pairedSeeksHit f rows launch (startupBanksOfPaid x).2
  exact ownerResultsOfPair f launch paid ready tail

theorem legacyOpenPaidLaunch : OpenPaidLaunch :=
  openPaidLaunchOfOwner legacyOpenOwnerResults

theorem Launch.successPath {x : Paid} {d w : MachineState}
    (launch : Launch x d w) (paid : PaidKept x) :
    let T := (program x.v).S x.r x.a
    T.outcome x.h x.p = .inr () →
      Issued.Path x.h image True (HaltResult x.entry x.h x.m (packetKey x.h x.roots) x.n) w :=
  (legacyOpenPaidLaunch paid launch).success

theorem PaidKept.issuePath {x : Paid} (paid : PaidKept x) :
    Issued.Path x.h image True (fun s =>
      KeptReady x.entry x.tree x.h (Signer.TopTokens.mark x.roots) (x.i+1) (x.j+1) s ∨
      HaltResult x.entry x.h x.m (packetKey x.h x.roots) x.n s) x.t :=
  paidIssueOfOpen legacyOpenPaidLaunch paid

#print axioms legacyOpenOwnerResults
#print axioms Launch.successPath
#print axioms legacyOpenPaidLaunch
#print axioms PaidKept.issuePath
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
