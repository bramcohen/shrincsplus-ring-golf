import SignLogRetainedBankSteps2752
import SignLogA5Selected2752
import SignLogRetainedSelectedPaths2752

/-! See SignLogRetainedBankFrom2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.Signer.Scan (Paying)
open Alias29.U2752.Signer.Scan.Attached.Route (Request)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark)
open LogCap (ComparedVisit answer saltAt tailEntry)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem selectedKept (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node)
    (tree : MachineState) (top : evalWithAnswerFn h (root scanFull sk) = some p)
    (ret : LogCap.BootProof.Returned sk m h p tree) (front : OwnerStartup sk m h)
    (start : Started sk m h (evalWithAnswerFn h (startup sk m))) :
    SelectedKept (LogCap.tailEntry sk m) tree (evalWithAnswerFn h (startup sk m)) h
      (Signer.TopTokens.mark p) := by
  intro fs i j old scan q t sel pay
  let x : Paid := ⟨sk,m,h,p,tree,fs,i,j,old,t,q,top,ret,front,start,scan.1,sel,pay⟩
  have paid : PaidKept x := PaidKept.ofScan scan
  obtain ⟨d,w,a,c,steps,bound,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal x paid.bankFrom.small
  obtain ⟨clean,comp,kept⟩ := launchVisitFrom launch
  refine ⟨clean,d,w,a,2794000000,ExitLink.steps steps,launch.request,comp,by omega,?_⟩
  intro f fail
  exact paid.bankFrom.move (kept f fail).kept

#print axioms selectedKept
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
