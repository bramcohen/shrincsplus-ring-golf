import SignLogLowerReturnDone2752
import SignLogRingReadSeek2752
import SignLogA5Induction2752
import SignLogA5Startup2752
import SignLogChoicePair2752
import SignLogFailureCounts2752
import SignLogPathCalls2752
import SignLogIndexedChoice2752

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
  intro T
  let u := (treeRun x.h w .ht2).1
  let v := (treeRun x.h u .ht1).1
  let z := (treeRun x.h v .ht0).1
  have third := lowerBodyBank (l := .ht2) (y := 0) (u := w) launch ⟨rfl,rfl⟩
  have top (h3 : (T.r3 x.h x.p).2.1 = true) :
      nextReady x d w .ht2 (T.r3 x.h x.p).2.2 u :=
    (Issue.Pass.transfer (v := x.v) (h := x.h) (w := w) (fun c => (0,0,c,x.p.2.2.2))
      0 x.p.2.2.1 .ht2 0 third.2.1.pass h3).1.1
  have second (h3 : (T.r3 x.h x.p).2.1 = true) :=
    lowerBodyBank (l := .ht1) (y := (T.r3 x.h x.p).2.2) (u := u) launch (top h3)
  have mid (h3 : (T.r3 x.h x.p).2.1 = true) (h2 : (T.r2 x.h x.p).2.1 = true) :
      nextReady x d w .ht1 (T.r2 x.h x.p).2.2 v :=
    (Issue.Pass.transfer (v := x.v) (h := x.h) (w := u) (fun b => (0,b,x.p.2.2))
      0 x.p.2.1 .ht1 (T.r3 x.h x.p).2.2 (second h3).2.1.pass h2).1.1
  have first (h3 : (T.r3 x.h x.p).2.1 = true) (h2 : (T.r2 x.h x.p).2.1 = true) :=
    lowerBodyBank (l := .ht0) (y := (T.r2 x.h x.p).2.2) (u := v) launch (mid h3 h2)
  have near (h3 : (T.r3 x.h x.p).2.1 = true) (h2 : (T.r2 x.h x.p).2.1 = true)
      (h1 : (T.r1 x.h x.p).2.1 = true) :
      nextReady x d w .ht0 (T.r1 x.h x.p).2.2 z :=
    (Issue.Pass.transfer (v := x.v) (h := x.h) (w := v) (fun a => (a,x.p.2))
      0 x.p.1 .ht0 (T.r2 x.h x.p).2.2 (first h3 h2).2.1.pass h1).1.1
  have init := (startupBanksOfPaid x).2
  have clean : Reached x.h T x.p := by
    constructor
    · exact Issue.clean_tree (v := x.v) (h := x.h) (l := .ht2)
        (fun c => (0,0,c,x.p.2.2.2)) 0 x.p.2.2.1 0 (.top x.p.2.2.2) rfl
        (goodFinish _ _ _ _ third.1)
    · intro h3
      exact Issue.clean_tree (v := x.v) (h := x.h) (l := .ht1)
        (fun b => (0,b,x.p.2.2)) 0 x.p.2.1 (T.r3 x.h x.p).2.2 (.suffix x.p.2.2) rfl
        (goodFinish _ _ _ _ (second h3).1)
    · intro h3 h2
      exact Issue.clean_tree (v := x.v) (h := x.h) (l := .ht0)
        (fun a => (a,x.p.2)) 0 x.p.1 (T.r2 x.h x.p).2.2 (.branch x.p.2) rfl
        (goodFinish _ _ _ _ (first h3 h2).1)
    · intro h3 h2 h1
      change Clean x.h (.leaf x.p) (owner x.v x.r x.a x.p (T.r1 x.h x.p).2.2)
      unfold Clean owner
      rw [calls_bind,calls_pure,List.append_nil]
      exact goodFinish _ _ _ _ (ownerBodyBank launch (near h3 h2 h1) init).1
  have both := choice_pair (h := x.h) (v := x.v) (w := w) (p := x.p) (r := x.r)
    (a := x.a) (b := 2794000000) (b3 := 721000000) (b2 := 698000567)
    (b1 := 674000346) (b0 := 700000359)
    (nextReady x d w .ht2) (nextReady x d w .ht1) (nextReady x d w .ht0) third.2.1
    (fun t s inc => (lowerBodyBank (l := .ht1) (y := t) (u := s) launch inc).2.1)
    (fun t s inc => (lowerBodyBank (l := .ht0) (y := t) (u := s) launch inc).2.1)
    (fun t s inc => by
      obtain ⟨_,yes,no⟩ := ownerBodyBank launch inc init
      exact ⟨yes,fun bad => (no bad).1⟩) (by decide +kernel)
  have kept : ∀ f, T.outcome x.h x.p = .inl f →
      HasCounts (runPrefix x.h w f).1 ∧ BankFrom x.old (runPrefix x.h w f).1 := by
    intro f bad
    refine of_stages (T := T) (h := x.h) (p := x.p)
      (P := fun j => HasCounts (runPrefix x.h w j).1 ∧ BankFrom x.old (runPrefix x.h w j).1)
      ?_ ?_ ?_ ?_ bad
    · exact fun _ => third.2.2
    · exact fun h3 _ => (second h3).2.2
    · exact fun h3 h2 _ => (first h3 h2).2.2
    · intro h3 h2 h1 no
      exact ((ownerBodyBank launch (near h3 h2 h1) init).2.2 no).2
  exact ⟨clean,⟨both.1,both.2,fun f e => (kept f e).1⟩,fun f e => (kept f e).2⟩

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
