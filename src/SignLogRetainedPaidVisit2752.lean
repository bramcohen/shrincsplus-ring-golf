import SignLogRetainedIssueCore2752
import SignLogRetainedRefusal2752
import SignLogBootComplete2752
import SignLogCapIssuePrefix2752

/-! See AltStoppedPaidLaunch2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Issue (treeRun haltRun)
open CapIssue (Arrived HaltResult packetKey)
open LogCap (ComparedVisit)
open Uniform2754.Calls.Digest (Stage)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

structure PaidLaunchWitness (x : Paid) (w : MachineState) : Prop where
  reached : Reached x.h ((program x.v).S x.r x.a) x.p
  compared : ComparedVisit x.h w ((program x.v).S x.r x.a) x.p 2794000000
  bank : ∀ f, ((program x.v).S x.r x.a).outcome x.h x.p = .inl f →
    BankFrom x.old (runPrefix x.h w f).1
  success : ((program x.v).S x.r x.a).outcome x.h x.p = .inr () →
    Issued.Path x.h image True (HaltResult x.entry x.h x.m (packetKey x.h x.roots) x.n) w

def OpenPaidLaunch : Prop :=
  ∀ {x : Paid} {d w : MachineState}, PaidKept x → Launch x d w → PaidLaunchWitness x w

theorem arrivedTree (h : Hash) (s : MachineState) (l : Layer) :
    Arrived s h (treeRun h s l).1 :=
  CapIssue.stopped image h (stop l) CYCLE_LIMIT s

theorem arrivedRun (h : Hash) (s : MachineState) (f : Stage) :
    Arrived s h (runPrefix h s f).1 := by
  let u := (treeRun h s .ht2).1
  let v := (treeRun h u .ht1).1
  let z := (treeRun h v .ht0).1
  have one := arrivedTree h s .ht2
  have two := one.trans (arrivedTree h u .ht1)
  have three := two.trans (arrivedTree h v .ht0)
  have four : Arrived z h (haltRun h z).1 :=
    CapIssue.stopped image h (fun t => t.pc = 0x8ce8 ∨ t.pc = 0x136c) CYCLE_LIMIT z
  cases f with
  | third => exact one
  | second => exact two
  | first => exact three
  | owner => exact three.trans four

theorem selectedKeptOfOpen (supply : OpenPaidLaunch) (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node)
    (tree : MachineState) (top : evalWithAnswerFn h (root scanFull sk) = some p)
    (ret : LogCap.BootProof.Returned sk m h p tree) (front : OwnerStartup sk m h)
    (start : Started sk m h (evalWithAnswerFn h (startup sk m))) :
    SelectedKept (LogCap.tailEntry sk m) tree (evalWithAnswerFn h (startup sk m)) h
      (Signer.TopTokens.mark p) := by
  intro fs i j old scan q t sel pay
  let x : Paid := ⟨sk,m,h,p,tree,fs,i,j,old,t,q,top,ret,front,start,scan.1,sel,pay⟩
  have paid : PaidKept x := PaidKept.ofScan scan
  obtain ⟨d,w,a,c,steps,bound,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal x paid.bankFrom.small
  have visit := supply paid launch
  refine ⟨visit.reached,d,w,a,2794000000,ExitLink.steps steps,launch.request,visit.compared,by omega,?_⟩
  intro f fail
  exact paid.bankFrom.move (visit.bank f fail).kept

theorem paidIssueOfOpen (supply : OpenPaidLaunch) : CapIssue.PaidIssue := by
  intro x paid
  obtain ⟨d,w,n,c,steps,_,_,launch⟩ :=
    LogCap.BootProof.physicalLaunchGoal x paid.bankFrom.small
  have visit := supply paid launch
  refine .steps steps ?_
  let T := (program x.v).S x.r x.a
  cases out : T.outcome x.h x.p with
  | inr unit =>
    cases unit
    exact (visit.success out).bind fun _ good => .next (.inr good)
  | inl f =>
    obtain ⟨_,agree,counts⟩ := visit.compared
    have keep := paid.bankFrom.move (visit.bank f out).kept
    have back := LogCap.retryIssued x.scan launch.request agree out (counts f out) keep
    exact (arrivedRun x.h w f).continueWith (back.bind fun _ again => .next (.inl again))

#print axioms arrivedTree
#print axioms arrivedRun
#print axioms selectedKeptOfOpen
#print axioms paidIssueOfOpen
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
