import SignLogA5Visit2752

/-! Paid selection on ScanB, preserving the failed bank. See SignLogA5Selected2752.md. -/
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

def SelectedB (entry tree v : MachineState) (h : Hash) (mark : Mark) : Prop :=
  ∀ fs i j old, ScanB entry tree h mark fs i j old → ∀ p t,
    selectPhys mark fs (answer entry h i) = some p → Paying old t i (answer entry h i) p →
    let T := (program v).S (LogCap.saltAt entry h i) (answer entry h i)
    Reached h T p ∧ ∃ decoded w a b, ExitLink image h t w a ∧
      Request LogCap.extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w ∧
      ComparedVisit h w T p b ∧ a+b+5 ≤ 2839000000 ∧
      ∀ f, T.outcome h p = .inl f → TopBank (runPrefix h w f).1

theorem selected (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node)
    (tree : MachineState) (top : evalWithAnswerFn h (root scanFull sk) = some p)
    (ret : LogCap.BootProof.Returned sk m h p tree) (front : OwnerStartup sk m h)
    (start : Started sk m h (evalWithAnswerFn h (startup sk m))) :
    SelectedB (LogCap.tailEntry sk m) tree (evalWithAnswerFn h (startup sk m)) h
      (Signer.TopTokens.mark p) := by
  intro fs i j old scan q t sel pay
  let x : Paid := ⟨sk,m,h,p,tree,fs,i,j,old,t,q,top,ret,front,start,scan.1,sel,pay⟩
  obtain ⟨d,w,a,c,steps,bound,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal x scan.2
  obtain ⟨clean,comp,kept⟩ := launchVisit launch
  exact ⟨clean,d,w,a,2794000000,ExitLink.steps steps,launch.request,comp,by omega,kept⟩

#print axioms selected
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
