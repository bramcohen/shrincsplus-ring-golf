import ReaderInstalledReceiptInduct2752
import ReaderInstalledErase2752
import ReaderInstalledForwardStart2752
import R9aPaymentSplit2752

/-! Specialize R9aPayment to the logged first seek. See ReaderInstalledProducer2752 §§41, 51. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile)
open PathWire.Selected (Offer)
open SignerLog.CapIssue (Arrived arrived_of_prefix)
open SignerLog.CapIssue.Payment (join)
open Issue (Prefix ownerStop haltRun)
open Issue.Opening (log_not_issued)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {x : Paid} {s t u d w z a b : MachineState} {y : ℕ}
open Uniform2752.SignRows (Stages)
open SignerLog.Refusal (Row)
open SignerLog.Scan (failedStage)
open Payment (RingCut Zero stages result chain)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Routed (LoggedAt)

open SignerLog.Reader.Replay (Passed WinningOrder winningOfSequence)

def PaidOrder (x : Paid) : Prop :=
  Passed (S x.sk x.m 0 0) x.h x.p ∧ WinningOrder x.sk x.m x.h x.p x.r x.a

theorem restrictedRing (go : Launch x d w) (cut : RingCut x d w u) :
    Passed (S x.sk x.m 0 0) x.h x.p ∧
    ((S x.sk x.m x.r x.a).r1 x.h x.p).2.2 = (result x .ht0).2.2 := by
  let U := S x.sk x.m x.r x.a
  let T := stages x
  have start : Started x.sk x.m x.h x.v := x.started
  have ok := (launchVisit go).1
  obtain ⟨_,_,bits,h1⟩ := cut.facts
  change (T.r3 x.h x.p).2.1 = true ∧ (T.r2 x.h x.p).2.1 = true at bits
  change (T.r1 x.h x.p).2.1 = true at h1
  have e3 : U.r3 x.h x.p = T.r3 x.h x.p :=
    start.leaf_eq (.top x.p.2.2.2) (fun z => (program z).ht2 x.p.2.2.2) x.p.2.2.1 ok.top
  have e2 : U.r2 x.h x.p = T.r2 x.h x.p := by
    rw [Stages.r2,e3]
    exact start.leaf_eq (.suffix x.p.2.2) (fun z => (program z).ht1 x.p.2.2
      (T.r3 x.h x.p).2.2) x.p.2.1 (ok.middle bits.1)
  have e1 : U.r1 x.h x.p = T.r1 x.h x.p := by
    rw [Stages.r1,e2]
    exact start.leaf_eq (.branch x.p.2) (fun z => (program z).ht0 x.p.2
      (T.r2 x.h x.p).2.2) x.p.1 (ok.bottom bits.1 bits.2)
  change Passed U x.h x.p ∧ (U.r1 x.h x.p).2.2 = (T.r1 x.h x.p).2.2
  rw [Passed,e3,e2,e1]
  exact ⟨⟨bits.1,bits.2,h1⟩,rfl⟩

theorem Front.paidOrder (f : Front x d w (result x .ht0).2.2 u s a b)
    (go : Launch x d w) (cut : RingCut x d w u) {n : ℕ}
    (seq : OrderTrace x.h x.p x.caller b n) (bound : n+84845 ≤ 666311421) :
    PaidOrder x := by
  obtain ⟨passed,target⟩ := restrictedRing go cut
  obtain ⟨j,path,jl⟩ := f.permittedRun
  have both := goodTrans x.h ownerStop (.leaf x.p) _ _ _ _ _ f.jump path
  obtain ⟨c,cost,xs,_,le,order⟩ := seq
  refine ⟨passed,winningOfSequence (n := 1+j) ?_ f.fresh.2.amount.2.1
    (le_of_eq f.fresh.2.amount.1) (by omega) order⟩
  rw [target,x.started.launch_eq.1]
  exact both.masked

theorem orderBudget.finish {P : MachineState → MachineState → Prop} {Q : Prop}
    (tail : orderBudget x.h x.p x.caller P a b 666311421 666311421)
    (win : ∀ n, OrderTrace x.h x.p x.caller b n → n+84845 ≤ 666311421 → Q) :
    receiptBudget x.h x.p (fun v t => P v t ∧ Q) a b 666311421 666311421 := by
  obtain ⟨t,v,i,j,left,right,alt⟩ := tail
  refine ⟨t,v,i,j,left,right,?_⟩
  rcases alt with ⟨⟨q,n,m,pre,post,eq,sel⟩,⟨typed,seq⟩,li,rj⟩ | retry
  · exact .inl ⟨⟨q,n,m,pre,post,eq,sel,win j seq rj⟩,typed,li,rj⟩
  · exact .inr retry

theorem Front.linkedReceipts (f : Front x d w (result x .ht0).2.2 u s a b)
    (launch : Launch x d w) (cut : RingCut x d w u)
    (logged : ForwardStored x.h x.p x.entry s a)
    (ready : nextReady x d w .ht0 (result x .ht0).2.2 u) (rows : OrdinaryRows x a) :
    receiptBudget x.h x.p (fun v t => LinkedSelection x v t ∧ PaidOrder x)
      s (model x (result x .ht0).2.2) 700000000 CYCLE_LIMIT := by
  have seq := Live.linkedPairedReceipts f rows launch logged ready (startupBanksOfPaid x).2
  have tail := orderBudget.finish (x := x) (Q := PaidOrder x) seq
    (fun _ order bound => f.paidOrder launch cut order bound)
  obtain ⟨i,left,il⟩ := f.actualTrace
  obtain ⟨j,path,jl⟩ := f.permittedRun
  have room : 700000001 ≤ CYCLE_LIMIT := by decide
  have both := goodTrans x.h ownerStop (.leaf x.p) _ _ _ _ _ f.jump path
  exact tail.prepend left f.lower f.counts f.kept both (by omega) (by omega)

#print axioms restrictedRing
#print axioms Front.paidOrder
#print axioms orderBudget.finish
#print axioms Front.linkedReceipts

theorem ringSplitForward (launch : Launch x d w) (cut : RingCut x d w u) :
    (∃ r t, FailedAt x r t) ∨ ∃ v t, ReturnedOffer x v t ∧ LoggedAt x v ∧ PaidOrder x := by
  obtain ⟨past,ready,bits,h1⟩ := cut.facts
  obtain ⟨s,a,b,f,logged⟩ := firstSeeksForward launch ready
  have rows := (RowRead.fromLog f launch logged.erase).rows
  obtain ⟨t,v,i,j,left,right,alt⟩ := f.linkedReceipts launch cut logged ready rows
  rcases alt with ⟨⟨q,n,m,pre,post,_,sel,order⟩,_⟩ |
    ⟨k,l,⟨c,eq⟩,other,sp,fr,cf,kept,_,room⟩
  · exact .inr ⟨q,t,⟨d,w,u,s,a,b,launch,cut,f,n,m,pre,post,sel.1⟩,sel.2,order⟩
  · subst k
    obtain ⟨r,ownerRow,pc,zero⟩ := zeroCaller c
    have frame := (LogCap.ring_frame x.scan f.ring f.table).move (frameAtReturn fr cf) sp
    refine .inl ⟨r,t,join past (arrived_of_prefix (f.pre.trans left.1)),
      frame.back x.scan ownerRow pc,zero,(f.topBank.move kept).small,?_⟩
    have miss : ((stages x).r0 x.h x.p).2 = none := modelZero right other room
    change ((stages x).r3 x.h x.p).2.1 = true ∧ ((stages x).r2 x.h x.p).2.1 = true at bits
    change ((stages x).r1 x.h x.p).2.1 = true at h1
    rw [ownerRow,Stages.outcome,if_pos bits.1,if_pos bits.2,if_pos h1,miss]

theorem launchSplitForward (launch : Launch x d w) (arr : Arrived x.t x.h w) :
    (∃ r t, FailedAt x r t) ∨ ∃ v t, ReturnedOffer x v t ∧ LoggedAt x v ∧ PaidOrder x := by
  rcases chain launch arr with ⟨l,t,zero⟩ | ⟨u,cut⟩
  · obtain ⟨past,back,tag,bad⟩ := zero.facts
    obtain ⟨_,_,_,record,_⟩ := zero
    exact .inl ⟨_,t,past,back,tag,record.top.small,bad⟩
  · exact ringSplitForward launch cut

/-- A caller zero gives the failure of the restricted visit at this invocation.
The successful arm keeps the physical search through the selected offer. -/
theorem paidOrdered (x : Paid) (bank : TopBank x.old) :
    (∃ r t, FailedAt x r t ∧
      evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage r)) ∨
    ∃ v t, ReturnedOffer x v t ∧ LoggedAt x v ∧ PaidOrder x := by
  obtain ⟨d,w,n,c,steps,_,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal x bank
  rcases launchSplitForward launch (.steps steps (.next rfl)) with ⟨r,t,fail⟩|out
  · have clean := (launchVisit launch).1
    refine .inl ⟨r,t,fail,?_⟩
    rw [compose,Stages.compose_eval,x.started.result clean]
    exact fail.2.2.2.2
  · exact .inr out

theorem paidSplitForward (x : Paid) (bank : TopBank x.old) :
    (∃ r t, FailedAt x r t ∧
      evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage r)) ∨
    ∃ v t, ReturnedOffer x v t ∧ LoggedAt x v := by
  rcases paidOrdered x bank with fail | ⟨v,t,out,log,_⟩
  · exact .inl fail
  · exact .inr ⟨v,t,out,log⟩

#print axioms paidOrdered
#print axioms ringSplitForward
#print axioms launchSplitForward
#print axioms paidSplitForward
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
