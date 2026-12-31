import R9aPaymentSplit2752

/-! Keep the actual searches at the three retained stages. See ReaderTracedReceipt2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer lower)
open Attached.Route (Report Picked HeadWord HeadFrame)
open Attached.Route.LowerCall (Preserved)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed)
open Issue (Prefix treeRun)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {x : Paid} {l : Layer} {y : ℕ} {d w u s t : MachineState}
open SignerLog.CapIssue (Arrived arrived_of_prefix)
open SignerLog.CapIssue.Payment (join)
open Uniform2754.Calls.Digest (Stage)
open SignerLog.Scan (failedStage)
open Uniform2752.SignRows (Stages)
noncomputable section

def TracedCut (x : Paid) (d w u : MachineState) : Prop :=
  RingCut x d w u ∧
  ∃ t₂ v₂ s₁ t₁ v₁ s₀ t₀ z,
    TracedStep x d w .ht2 (input x .ht2) w w t₂ (input x .ht1) v₂ s₁ ∧
    TracedStep x d w .ht1 (input x .ht1) v₂ s₁ t₁ (input x .ht0) v₁ s₀ ∧
    TracedStep x d w .ht0 (input x .ht0) v₁ s₀ t₀ (result x .ht0).2.2 u z

theorem tracedLayer (launch : Launch x d w) (chain : Chain x d w l u)
    (entry : Entry x d w l (input x l) u s) :
    (∃ t, Zero x d w l t) ∨
    ∃ t v z, TracedStep x d w l (input x l) u s t (result x l).2.2 v z := by
  obtain ⟨t,i,qs,pre,room,rep,keep,top,allowed,both⟩ :=
    lowerReturns x d w l (input x l) u s launch entry x.h
  have r : Search x d w l (input x l) u s t :=
    ⟨entry,⟨i,pre,room⟩,rep,keep,top,qs,allowed,both⟩
  by_cases hit : (result x l).2.1 = true
  · obtain ⟨z,step⟩ := r.carryTrace hit
    exact .inr ⟨t,_,z,step⟩
  · exact .inl ⟨t,u,s,chain,r,r.compare.2 (mt (flag x l).mpr hit)⟩

theorem tracedChain (launch : Launch x d w) (arr : Arrived x.t x.h w) :
    (∃ l t, Zero x d w l t) ∨ ∃ v, TracedCut x d w v := by
  have c2 : Chain x d w .ht2 w := .top arr
  have e2 : Entry x d w .ht2 (input x .ht2) w w :=
    ⟨⟨launch.bank,((BankFrame.attached launch.hit).trans (.of_path launch.frame)).kept⟩,
      launch.bank,rfl,launch.request,launch.counts,⟨0,Prefix.refl,by decide⟩,
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩,.inl ⟨rfl,rfl⟩⟩
  rcases tracedLayer launch c2 e2 with ⟨t,bad⟩|⟨t₂,v,z,a⟩
  · exact .inl ⟨.ht2,t,bad⟩
  have c1 := Chain.mid c2 a.1
  have m := a.1.step
  have e1 : Entry x d w .ht1 (input x .ht1) v z :=
    ⟨(banksOfStep m).1,(banksOfStep m).2,⟨_,v,m⟩,m.2.2.2.2.1,m.2.2.2.2.2.2.1,
      ⟨567,m.2.2.1,by decide⟩,m.2.2.2.1,.inr m.2.2.2.2.2.1⟩
  rcases tracedLayer launch c1 e1 with ⟨t,bad⟩|⟨t₁,v',z',b⟩
  · exact .inl ⟨.ht1,t,bad⟩
  have c0 := Chain.low c1 b.1
  have n := b.1.step
  have e0 : Entry x d w .ht0 (input x .ht0) v' z' :=
    ⟨(banksOfStep n).1,(banksOfStep n).2,⟨_,v,z,_,v',m,n⟩,n.2.2.2.2.1,n.2.2.2.2.2.2.1,
      ⟨346,n.2.2.1,by decide⟩,n.2.2.2.1,.inr n.2.2.2.2.2.1⟩
  rcases tracedLayer launch c0 e0 with ⟨t,bad⟩|⟨t,u,s,c⟩
  · exact .inl ⟨.ht0,t,bad⟩
  exact .inr ⟨u,⟨v',z',t,s,c0,c.1⟩,t₂,v,z,t₁,v',z',t,s,a,b,c⟩

#print axioms tracedLayer
#print axioms tracedChain
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment

noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open Issue (Prefix ownerStop)
open Attached.Route.HeadTrail (labels nonces divisor)
open Uniform2752.CountScreen (newCT)

open Payment (TracedCut Search input result)

def SearchTrace (x : Paid) (d w : MachineState) {z : MachineState}
    (pr : PathWire.Prior x.p d z) : Prop :=
  ∀ l : Attached.Layer, ∃ u s,
    Search x d w l (input x l) u s (pr.first (Attached.lower l)) ∧
    (pr.first (Attached.lower l)).getReg .x10 = 1

theorem Front.tracedPrior (f : Front x d w y u z a b)
    (launch : Launch x d w) (cut : TracedCut x d w u) :
    ∃ pr : PathWire.Prior x.p d z,
      SearchTrace x d w pr ∧ pr.call2 = w ∧ pr.ring = z ∧ HeadTrail pr ∧
      HeadTrail.Inputs pr ∧ UpperStages x pr ∧
      ∀ l, PathWire.LowerSiblings x.p l (pr.pairs l) (pr.first l) := by
  obtain ⟨_,t₂,v₂,s1,t₁,v₁,s0,t₀,z',two,one,zero⟩ := cut
  obtain ⟨r2,a2,e2,ret2,p2,h2,b2,slots2⟩ := two
  obtain ⟨r1,a1,e1,ret1,p1,h1,b1,slots1⟩ := one
  obtain ⟨r0,a0,e0,ret0,p0,h0,b0,slots0⟩ := zero
  subst t₂
  subst t₁
  subst t₀
  have pre := r0.step.2.2.1
  have same : z' = z := by
    have p : Prefix image x.h ownerStop u z' 359 := pre
    exact congrArg Prod.fst ((p 0).symm.trans (f.pre 0))
  subst z'
  let pr : PathWire.Prior x.p d z :=
    ⟨w,s1,s0,z,launch.table,launch.top,launch.frame,a2,a1,a0,fun _ _ _ => rfl⟩
  refine ⟨pr,?_,rfl,rfl,⟨h2,h1,h0,fun _ _ => rfl⟩,⟨launch.blank,launch.other,?_,?_⟩,⟨ret2,ret1,ret0,p2,p1,p0⟩,?_⟩
  · intro l
    cases l with
    | ht2 => exact ⟨w,w,r2.search,r2.one⟩
    | ht1 => exact ⟨v₂,s1,r1.search,r1.one⟩
    | ht0 => exact ⟨v₁,s0,r0.search,r0.one⟩
  · apply HeadTrail.four
    · exact b0.1
    · exact b1.1
    · exact b2.1
    · exact launch.nonce
  · apply HeadTrail.four
    · exact b0.2.1
    · exact b1.2.1
    · exact b2.2.1
    · exact launch.label
  · intro l
    cases l with
    | ht2 => exact slots2
    | ht1 => exact slots1
    | ht0 => exact slots0

theorem Front.tracedHead {h : Stores.Owner.Height} {c : ℕ → ℕ}
    (f : Front x d w y u z a b) (launch : Launch x d w)
    (cut : TracedCut x d w u) (k : Held a b s t) (p : Roots h c s t)
    (reads : OfferReads x s) (dn : Done x.caller s i (x.h (query s)))
    (hit : i.getReg .x10 = 1) : ∃ r : Retained x d w z s i, KeptHead r ∧ SearchTrace x d w r.pr := by
  obtain ⟨A,dig,pl,mk,idx⟩ := x.acceptedAt
  have g := f.physicalOffer launch k p reads dn hit
  obtain ⟨pr,trace,c2,ring,trail,data,stages,lower⟩ := f.tracedPrior launch cut
  have za : Span z a := fun q lo hi => f.pair.first.storage q (.inl (.inr ⟨lo,hi⟩))
  have frame : HeadFrame z a := fun q hq => f.pair.first.storage q (.inr hq)
  have last : Span a s := fun q lo hi => k.left q (by omega)
  have atS := (trail.move za frame).move last k.left.head
  let moved := ((pr.move za).move last).move g.done.path_span
  obtain ⟨o,src,uniq⟩ := g.actual moved launch.siblings lower
  have offer : Offer s i (profileIndex A) x.rowIndex x.h (CapIssue.salt x.entry x.h x.n) := by
    rw [idx,x.salt_eq]
    exact g
  have unique : ∀ path, Tail (profileIndex A) x.rowIndex
      (observed (profileIndex A) x.rowIndex s) i path → path = o.fields (profileIndex A) := by
    rw [idx]
    exact uniq
  let r : Retained x d w z s i :=
    ⟨A,dig,pl,mk,idx,x.reply_eq.trans dig,moved,o,c2,ring,src,offer,unique⟩
  refine ⟨r,?_,trace⟩
  refine ⟨⟨stages.two,stages.one,stages.zero,stages.pickTwo,stages.pickOne,stages.pickZero⟩,
    handBuffer trail.zero,handBuffer trail.one,handBuffer trail.two,
    fun l _ hj => atS.triple_mark l hj,?_,?_,?_,?_⟩
  · intro l
    rw [r.nonceInput,atS.nonce_value data.pads]
    revert l
    apply HeadTrail.four <;> rfl
  · intro l
    rw [r.labelInput,atS.carry_value data.pads]
    revert l
    apply HeadTrail.four <;> rfl
  · apply HeadTrail.four
    · exact data.first 0
    · exact data.first 1
    · exact data.first 2
    · exact data.first 3
  · apply HeadTrail.four
    · exact atS.target_newCT 0
    · exact atS.target_newCT 1
    · exact atS.target_newCT 2
    · exact atS.target_newCT 3

#print axioms Front.tracedPrior
#print axioms Front.tracedHead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end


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

open Payment (TracedCut tracedChain)

def TracedOffer (x : Paid) (v t : MachineState) : Prop :=
  ReturnedOffer x v t ∧
  ∃ (d w u z a b right : MachineState) (y : ℕ) (r : Retained x d w z v t),
    KeptHead r ∧ Front x d w y u z a b ∧ Launch x d w ∧ Held a b v right ∧
    SearchTrace x d w r.pr ∧ OrdinaryRows x a

theorem tracedRingSplit (launch : Launch x d w) (cut : TracedCut x d w u) :
    (∃ r t, FailedAt x r t ∧ BankFrom x.old t) ∨ ∃ v t, TracedOffer x v t := by
  obtain ⟨past,ready,bits,h1⟩ := cut.1.facts
  obtain ⟨s,a,b,f,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨t,v,i,j,left,right,alt⟩ := f.pairReceipts launch ready rows
  rcases alt with ⟨⟨q,n,m,pre,post,_,sel⟩,_⟩ |
    ⟨k,l,⟨c,eq⟩,other,sp,fr,cf,kept,_,room⟩
  · have out : ReturnedOffer x q t :=
      ⟨d,w,u,s,a,b,launch,cut.1,f,n,m,pre,post,d,w,_,u,s,a,b,launch,f,ready,sel⟩
    obtain ⟨right,h,c,keep,roots,reads,chosen⟩ := sel
    obtain ⟨r,head,trace⟩ := f.tracedHead launch cut keep roots reads chosen.done chosen.hit
    exact .inr ⟨q,t,out,d,w,u,s,a,b,right,_,r,head,f,launch,keep,trace,rows⟩
  · subst k
    obtain ⟨r,ownerRow,pc,zero⟩ := zeroCaller c
    have frame := (LogCap.ring_frame x.scan f.ring f.table).move (frameAtReturn fr cf) sp
    refine .inl ⟨r,t,⟨join past (arrived_of_prefix (f.pre.trans left.1)),
      frame.back x.scan ownerRow pc,zero,(f.topBank.move kept).small,?_⟩,f.topBank.move kept⟩
    have miss : ((stages x).r0 x.h x.p).2 = none := modelZero right other room
    change ((stages x).r3 x.h x.p).2.1 = true ∧ ((stages x).r2 x.h x.p).2.1 = true at bits
    change ((stages x).r1 x.h x.p).2.1 = true at h1
    rw [ownerRow,Stages.outcome,if_pos bits.1,if_pos bits.2,if_pos h1,miss]

theorem tracedLaunchSplit (launch : Launch x d w) (arr : Arrived x.t x.h w) :
    (∃ r t, FailedAt x r t ∧ BankFrom x.old t) ∨ ∃ v t, TracedOffer x v t := by
  rcases tracedChain launch arr with ⟨l,t,zero⟩ | ⟨u,cut⟩
  · obtain ⟨past,back,tag,bad⟩ := zero.facts
    obtain ⟨_,_,_,record,_⟩ := zero
    exact .inl ⟨_,t,⟨past,back,tag,record.top.small,bad⟩,record.top⟩
  · exact tracedRingSplit launch cut

/-- A caller zero gives the failure of the restricted visit at this invocation.
The successful arm keeps the physical search through the selected offer. -/
theorem tracedPaidSplit (x : Paid) (bank : TopBank x.old) :
    (∃ r t, FailedAt x r t ∧ BankFrom x.old t ∧
      evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage r)) ∨
    ∃ v t, TracedOffer x v t := by
  obtain ⟨d,w,n,c,steps,_,_,launch⟩ := LogCap.BootProof.physicalLaunchGoal x bank
  rcases tracedLaunchSplit launch (.steps steps (.next rfl)) with ⟨r,t,fail,kept⟩|out
  · have clean := (launchVisit launch).1
    refine .inl ⟨r,t,fail,kept,?_⟩
    rw [compose,Stages.compose_eval,x.started.result clean]
    exact fail.2.2.2.2
  · exact .inr out

#print axioms tracedRingSplit
#print axioms tracedLaunchSplit
#print axioms tracedPaidSplit
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
