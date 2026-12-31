import R9aPaymentReturn2752
import SignLogA5Visit2752

/-! See docs/reduction/R9aPaymentSearch2752.md. -/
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

/-- A literal chain of three returned records, the owner entry, and a
split of the physical prefix at the chosen callback. -/
def ReturnedOffer (x : Paid) (v t : MachineState) : Prop :=
  ∃ d w u s a b, Launch x d w ∧ RingCut x d w u ∧
    Front x d w (result x .ht0).2.2 u s a b ∧
    ∃ n m, Prefix image x.h ownerStop s v n ∧ Prefix image x.h ownerStop v t m ∧
      AtSelection x v t

theorem ReturnedOffer.arrived {v : MachineState} (out : ReturnedOffer x v t) :
    Arrived x.t x.h t := by
  obtain ⟨_,_,_,_,_,_,_,cut,f,_,_,pre,post,_⟩ := out
  exact join cut.facts.1 (arrived_of_prefix (f.pre.trans (pre.trans post)))

theorem ReturnedOffer.offer {v : MachineState} (out : ReturnedOffer x v t) :
    Offer v t (profile x.p) x.rowIndex x.h x.r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := out
  exact sel.offer

theorem ReturnedOffer.keptHead {v : MachineState} (out : ReturnedOffer x v t) :
    ∃ (d w u z a b right : MachineState) (y : ℕ) (r : Retained x d w z v t),
      KeptHead r ∧ Front x d w y u z a b ∧ Launch x d w ∧ Held a b v right := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := out
  obtain ⟨d,w,y,u,z,a,b,launch,f,ready,right,h,c,keep,roots,reads,chosen⟩ := sel
  obtain ⟨r,head⟩ := f.keptHead launch ready keep roots reads chosen.done chosen.hit
  exact ⟨d,w,u,z,a,b,right,y,r,head,f,launch,keep⟩

def FailedAt (x : Paid) (r : Row) (t : MachineState) : Prop :=
  Arrived x.t x.h t ∧
  LogCap.Back x.entry x.tree x.h (Signer.TopTokens.mark x.roots) x.fs x.i x.j x.p r t ∧
    t.getReg .x10 = 0 ∧ TopBank t ∧
    (stages x).outcome x.h x.p = Sum.inl (failedStage r)

theorem ringSplit (launch : Launch x d w) (cut : RingCut x d w u) :
    (∃ r t, FailedAt x r t) ∨ ∃ v t, ReturnedOffer x v t := by
  obtain ⟨past,ready,bits,h1⟩ := cut.facts
  obtain ⟨s,a,b,f,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨t,v,i,j,left,right,alt⟩ := f.receipts launch ready rows
  rcases alt with ⟨⟨q,n,m,pre,post,_,sel⟩,_⟩ |
    ⟨k,l,⟨c,eq⟩,other,sp,fr,cf,kept,_,room⟩
  · exact .inr ⟨q,t,d,w,u,s,a,b,launch,cut,f,n,m,pre,post,sel⟩
  · subst k
    obtain ⟨r,ownerRow,pc,zero⟩ := zeroCaller c
    have frame := (LogCap.ring_frame x.scan f.ring f.table).move (frameAtReturn fr cf) sp
    refine .inl ⟨r,t,join past (arrived_of_prefix (f.pre.trans left.1)),
      frame.back x.scan ownerRow pc,zero,(f.topBank.move kept).small,?_⟩
    have miss : ((stages x).r0 x.h x.p).2 = none := modelZero right other room
    change ((stages x).r3 x.h x.p).2.1 = true ∧ ((stages x).r2 x.h x.p).2.1 = true at bits
    change ((stages x).r1 x.h x.p).2.1 = true at h1
    rw [ownerRow,Stages.outcome,if_pos bits.1,if_pos bits.2,if_pos h1,miss]

theorem launchSplit (launch : Launch x d w) (arr : Arrived x.t x.h w) :
    (∃ r t, FailedAt x r t) ∨ ∃ v t, ReturnedOffer x v t := by
  rcases chain launch arr with ⟨l,t,zero⟩ | ⟨u,cut⟩
  · obtain ⟨past,back,tag,bad⟩ := zero.facts
    obtain ⟨_,_,_,record,_⟩ := zero
    exact .inl ⟨_,t,past,back,tag,record.top.small,bad⟩
  · exact ringSplit launch cut

/-- A caller zero gives the failure of the restricted visit at this invocation.
The successful arm keeps the physical search through the selected offer. -/
theorem paidSplit (x : Paid) (bank : TopBank x.old) :
    (∃ r t, FailedAt x r t ∧
      evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage r)) ∨
    ∃ v t, ReturnedOffer x v t := by
  obtain ⟨d,w,n,c,steps,_,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal x bank
  rcases launchSplit launch (.steps steps (.next rfl)) with ⟨r,t,fail⟩|out
  · have clean := (launchVisit launch).1
    refine .inl ⟨r,t,fail,?_⟩
    rw [compose,Stages.compose_eval,x.started.result clean]
    exact fail.2.2.2.2
  · exact .inr out

#print axioms ReturnedOffer.arrived
#print axioms ReturnedOffer.offer
#print axioms ReturnedOffer.keptHead
#print axioms ringSplit
#print axioms launchSplit
#print axioms paidSplit
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
