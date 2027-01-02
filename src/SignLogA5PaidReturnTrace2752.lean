import SignLogA5PaidLowerTrace2752
import R9aPaymentReturn2752

/-! See PaidOwnerReturn2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.KeygenPath (selfRunUntil)
set_option autoImplicit false

theorem unstop_prefix {h : Hash} {stop : MachineState → Prop} {s t : MachineState} {n : ℕ}
    (pre : Prefix image h stop s t n) : Prefix image h (fun _ => False) s t n := by
  let endState := evalWithAnswerFn h (selfRunUntil image stop n s)
  have observed := pre 0
  change (endState.1, endState.2.steps) = (t, n) at observed
  have path := (less_stops h (early := stop) (later := fun _ => False) (fun _ f => f.elim) n s).1
  change Prefix image h (fun _ => False) s endState.1 endState.2.steps at path
  rwa [congrArg Prod.fst observed, congrArg Prod.snd observed] at path

theorem issuedHalt {s : MachineState} (ok : issued s = true) : Issued.Halt image s := by
  unfold issued at ok
  split at ok
  next op =>
    obtain ⟨mode,code⟩ := of_decide_eq_true ok
    exact ⟨op,mode,code⟩
  · contradiction

#print axioms unstop_prefix
#print axioms issuedHalt
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Attached (revealSteps advanceCost)
open Issue (ownerStop Prefix TracePrefix unstop_prefix unstop_trace issuedHalt)
open Issue.Opening (Typed)
open Uniform2752.Reuse.Mask (Addr)
open SignerLog.Scan (failedStage)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem QuerySpan.ofGood {h : Hash} {guard : MachineState → Prop} {a : Addr}
    {s t : MachineState} {n : ℕ} (span : good h guard a s t n) : QuerySpan h s t := by
  obtain ⟨pre,qs,trace,tags⟩ := span
  obtain ⟨path,reads⟩ := unstop_trace pre trace
  exact ⟨n,qs,path,reads,fun q mem => (tags q mem).1⟩

variable {x : Paid} {d w u z : MachineState}

theorem ownerReturnTrace (launch : Launch x d w)
    (ready : nextReady x d w .ht0 (result x .ht0).2.2 u)
    (reveal : ∃ c, Steps image u (revealSteps .ht0 + advanceCost .ht0) c z)
    (bank : BankFrom x.tree x.old) :
    ∃ t, QuerySpan x.h z t ∧ (RetryCutWithBank x t ∨ Issued.Halt image t) := by
  obtain ⟨s,a,b,front,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨_,run⟩ := reveal
  have stopped := unstop_prefix front.pre
  have fixed := (LogCap.Price.ordinary_prefix (h := x.h) run).1
  have first := congrArg Prod.fst (stopped 0)
  have second := congrArg Prod.fst (fixed 0)
  have same : s = z := first.symm.trans second
  subst z
  obtain ⟨t,v,i,j,actual,_,out⟩ := front.receipts launch ready rows
  have span := QuerySpan.ofGood actual
  rcases out with ⟨⟨q,_,_,_,_,_,selected⟩,_,_,_⟩ |
      ⟨k,_,⟨retry,eq⟩,_,sp,frame,counts,kept,_,_⟩
  · have offer := AtSelection.offer selected
    obtain ⟨path,⟨l,r,n,ps,fields⟩,_⟩ := PathWire.Selected.witness offer
    have typed : Typed t := ⟨l,r,n,ps,PathWire.profile x.p,offer.ok.head.attach path,fields⟩
    obtain ⟨e,len,pre,trace,_,issued,_⟩ := packed x.h t typed
    have tail : good x.h ownerStop (.leaf x.p) t e len := ⟨pre,[],trace,by simp⟩
    exact ⟨e,span.trans (.ofGood tail),.inr (issuedHalt issued)⟩
  · subst k
    obtain ⟨r,ownerRow,pc,zero⟩ := zeroCaller retry
    have moved := (LogCap.ring_frame x.scan front.ring front.table).move
      (frameAtReturn frame counts) sp
    have back := moved.back x.scan ownerRow pc
    have keptBank := bank.move (front.topBank.move kept).kept
    obtain ⟨e,_,_,tail,cut⟩ := back.zero_kept_steps LogCap.installed keptBank zero
    exact ⟨e,span.trans (.steps tail),.inl ⟨failedStage r,cut⟩⟩

theorem paidReturnTrace (x : Paid) (bank : BankFrom x.tree x.old) :
    ∃ t, QuerySpan x.h x.t t ∧ (RetryCutWithBank x t ∨ Issued.Halt image t) := by
  obtain ⟨d,w,_,_,launchSteps,_,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal x bank.small
  have first := QuerySpan.steps (h := x.h) launchSteps
  rcases paidLowerTrace launch bank with ⟨t,trace,cut⟩ | ⟨u,z,trace,ready,reveal⟩
  · exact ⟨t,first.trans trace,.inl cut⟩
  · obtain ⟨t,owner,last⟩ := ownerReturnTrace launch ready reveal bank
    exact ⟨t,(first.trans trace).trans owner,last⟩

#print axioms QuerySpan.ofGood
#print axioms ownerReturnTrace
#print axioms paidReturnTrace
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
