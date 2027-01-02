import SignLogLowerReturnDone2752
import SignLogRingReadSeek2752
import SignLogA5Induction2752
import SignLogA5Startup2752
import SignLogChoicePair2752
import SignLogFailureCounts2752
import SignLogPathCalls2752
import SignLogIndexedChoice2752
import SignLogRetainedVisitCompose2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Alias29.U2752.LogCap (HasCounts)
open Alias29.U2752.LogHeap.Logical.Traverse (judgeIndex)
open Issue (treeRun)
theorem lowerBodyBank {x : Paid} {d w u : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (inc : incoming x d w l y u) :
    finished x.h (stop l) (addr (judgeIndex l) x.p) (start x.v (baseAt x.p l) y l) ∧
    Compare x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
      (nextReady x d w l) (allowance l) ∧ HasCounts (treeRun x.h u l).1 ∧
      BankFrom x.old (treeRun x.h u l).1 := by
  obtain ⟨s,entry⟩ := entryOfIncoming launch inc
  exact lowerBodyFromReport entry (entryProduct launch entry)

def lowerBodyGoal : Prop :=
  ∀ (x : Paid) (d w : MachineState), Launch x d w →
    ∀ l y u, incoming x d w l y u →
      finished x.h (stop l) (addr (judgeIndex l) x.p)
        (start x.v (baseAt x.p l) y l) ∧
      Compare x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
        (nextReady x d w l) (allowance l) ∧
      HasCounts (treeRun x.h u l).1

theorem lowerBody : lowerBodyGoal := by
  intro x d w launch l y u inc
  obtain ⟨allowed,matchRun,counts,_⟩ := lowerBodyBank launch inc
  exact ⟨allowed,matchRun,counts⟩
end

section
open ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.LogCap (HasCounts)
open Issue (ownerStop haltRun)
theorem ownerBodyBank {x : Paid} {d w u : MachineState} {y : ℕ}
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) (init : nextBank .ht0 x.v) :
    finished x.h ownerStop (.leaf x.p) (ownerStart x.v x.r x.a x.p y) ∧
    ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
      Succeeds image x.h u (700000359+1)) ∧
    ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none →
      Miss u (haltRun x.h u).1 .owner (haltRun x.h u).2.steps 700000359 ∧
      HasCounts (haltRun x.h u).1 ∧ BankFrom x.old (haltRun x.h u).1) := by
  obtain ⟨s,a,b,f,rows⟩ := firstSeeksWithRows launch ready
  exact ownerBodyFromSeeks f (Live.pairedSeeks f rows launch init)
end

section
open RiscvZkvm.Rv64
open Issue (treeRun)
open Uniform2752.Asked (calls_bind calls_pure)
open LogCap (HasCounts ComparedVisit)
theorem launchVisitFrom {x : Paid} {d w : MachineState} (launch : Launch x d w) :
    let T := (program x.v).S x.r x.a
    Reached x.h T x.p ∧ ComparedVisit x.h w T x.p 2794000000 ∧
      ∀ f, T.outcome x.h x.p = .inl f → BankFrom x.old (runPrefix x.h w f).1 := by
  exact launchVisitFromParts (x := x) (d := d) (w := w)
    (fun l y u inc => lowerBodyBank (l := l) (y := y) (u := u) launch inc)
    (fun y u inc => ownerBodyBank (y := y) (u := u) launch inc (startupBanksOfPaid x).2)

theorem launchVisit {x : Paid} {d w : MachineState} (launch : Launch x d w) :
    let T := (program x.v).S x.r x.a
    Reached x.h T x.p ∧ ComparedVisit x.h w T x.p 2794000000 ∧
      ∀ f, T.outcome x.h x.p = .inl f → TopBank (runPrefix x.h w f).1 := by
  obtain ⟨reach,comp,keep⟩ := launchVisitFrom launch
  exact ⟨reach,comp,fun f bad => (keep f bad).small⟩
end

section
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.Signer.Scan (Paying)
open Alias29.U2752.Signer.Scan.Attached.Route (Request)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark)
open LogCap (ComparedVisit answer saltAt tailEntry)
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
end

#print axioms selected
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
