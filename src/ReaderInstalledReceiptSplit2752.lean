import ReaderInstalledReceiptInduct2752
import ReaderInstalledErase2752
import ReaderInstalledForwardStart2752
import R9aPaymentSplit2752

/-! Specialize R9aPayment to the logged first seek. See ReaderInstalledProducer2752 §41. -/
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

theorem Front.linkedReceipts (f : Front x d w y u s a b) (launch : Launch x d w)
    (logged : ForwardStored x.h x.p x.entry s a)
    (ready : nextReady x d w .ht0 y u) (rows : OrdinaryRows x a) :
    receiptBudget x.h x.p (LinkedSelection x) s (model x y) 700000000 CYCLE_LIMIT := by
  have tail := Live.linkedPairedReceipts f rows launch logged ready (startupBanksOfPaid x).2
  obtain ⟨i,left,il⟩ := f.actualTrace
  obtain ⟨j,path,jl⟩ := f.permittedRun
  have room : 33688580 ≤ CYCLE_LIMIT := by decide
  have both := goodTrans x.h ownerStop (.leaf x.p) _ _ _ _ _ f.jump path
  exact tail.prepend left f.lower f.counts f.kept both (by omega) (by omega)

#print axioms Front.linkedReceipts

theorem ringSplitForward (launch : Launch x d w) (cut : RingCut x d w u) :
    (∃ r t, FailedAt x r t) ∨ ∃ v t, ReturnedOffer x v t ∧ LoggedAt x v := by
  obtain ⟨past,ready,bits,h1⟩ := cut.facts
  obtain ⟨s,a,b,f,logged⟩ := firstSeeksForward launch ready
  have rows := (RowRead.fromLog f launch logged.erase).rows
  obtain ⟨t,v,i,j,left,right,alt⟩ := f.linkedReceipts launch logged ready rows
  rcases alt with ⟨⟨q,n,m,pre,post,_,sel⟩,_⟩ |
    ⟨k,l,⟨c,eq⟩,other,sp,fr,cf,kept,_,room⟩
  · exact .inr ⟨q,t,⟨d,w,u,s,a,b,launch,cut,f,n,m,pre,post,sel.1⟩,sel.2⟩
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
    (∃ r t, FailedAt x r t) ∨ ∃ v t, ReturnedOffer x v t ∧ LoggedAt x v := by
  rcases chain launch arr with ⟨l,t,zero⟩ | ⟨u,cut⟩
  · obtain ⟨past,back,tag,bad⟩ := zero.facts
    obtain ⟨_,_,_,record,_⟩ := zero
    exact .inl ⟨_,t,past,back,tag,record.top.small,bad⟩
  · exact ringSplitForward launch cut

/-- A caller zero gives the failure of the restricted visit at this invocation.
The successful arm keeps the physical search through the selected offer. -/
theorem paidSplitForward (x : Paid) (bank : TopBank x.old) :
    (∃ r t, FailedAt x r t ∧
      evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage r)) ∨
    ∃ v t, ReturnedOffer x v t ∧ LoggedAt x v := by
  obtain ⟨d,w,n,c,steps,_,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal x bank
  rcases launchSplitForward launch (.steps steps (.next rfl)) with ⟨r,t,fail⟩|out
  · have clean := (launchVisit launch).1
    refine .inl ⟨r,t,fail,?_⟩
    rw [compose,Stages.compose_eval,x.started.result clean]
    exact fail.2.2.2.2
  · exact .inr out

#print axioms ringSplitForward
#print axioms launchSplitForward
#print axioms paidSplitForward
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
