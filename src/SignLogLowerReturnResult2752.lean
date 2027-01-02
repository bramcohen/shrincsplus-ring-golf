import SignLogLowerReturnModel2752

/-! Reduce LowerReturns to payload bounds on records of reachable heaps.
The paired models receive their prefixes from one execution of together. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer lower resultPC)
open Attached.Route (row cursor Picked HeadTrail Report)
open Attached.Route.LowerCall (Safe Preserved)
open Alias29.U2752.LogHeap.Logical (Inputs Heap Source H₀ shape_zero links_zero leaves)
open Alias29.U2752.LogHeap.Logical.Traverse (Produced Won FinishAt ValidTag
  OffersAt OfferCreditClock together_with_judged_offers allowJoin heapAllowed treeNumber zeroArchive judgeIndex
  HeapRows NativeOffer NativeOfferTape NativeOfferStatuses)
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Digest (Place)
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

/-- Only the nonce and stored labels need a record invariant. The marks
come from the incoming bank carried by the physical caller. -/
def RecordBounds (p : Place) (l : Layer) : Prop :=
  ∀ (I : Inputs) (G : Heap) (t : MachineState),
    (∀ f, f < leaves l → ∀ k ∈ [2,5,8], (I.triple f k).toNat < 2) →
    Produced l I G → Won l I G t →
    ∃ pairs, Picked p l pairs t ∧
      (Lower.nonce t (Lower.chosen (lower l) (Attached.Route.row p l) 0 pairs)).toNat <
        Wire.leafNonceR (wireIndex l) ∧
      Lower.label (lower l) (Attached.Route.row p l) pairs t < 131 * 2^HeadTrail.width (wireIndex l) ∧
      PathWire.LowerSiblings p (lower l) pairs t

variable {x : Paid} {s d w u v t b c : MachineState} {l : Layer} {y : ℕ}
  {h : Hash} {I : Inputs} {tag : Option Heap} {qs : List Query}

theorem matchModels (entry : Entry x d w l y u s) (bounds : RecordBounds x.p l)
    (frame : Attached.Route.LowerCall.Preserved s t) (prev : incomingBank l t) (fresh : nextBank l t)
    (bits : ∀ f, f < leaves l → ∀ k ∈ [2,5,8], (I.triple f k).toNat < 2)
    (built : ∃ st calls, Builder h l s st calls ∧ Shared l I st ∧ (∀ m, LowerLeaf.All.Buffer m st t))
    (tree : I.tree.toNat = treeNumber x.p l) (valid : ValidTag l I h tag) (finish : FinishAt h l I tag t)
    (base : ModelRun x l y h (baseAt x.p l) I tag qs b)
    (chosen : ModelRun x l y h (chosenAt x.p l) I tag qs c) :
    Report retryExtra x.p l s t ∧ AlignedAt h x l y s t qs := by
  have keep : Attached.Route.Frame retryExtra s t := frame.frame Offers.extra_safe
  cases tag with
  | none =>
    obtain ⟨pc,zero,sp⟩ := finish
    obtain ⟨ret,flag,_⟩ := base.result
    obtain ⟨j,path,tr,cap⟩ := base.path
    exact ⟨⟨pc,.inr (.inl zero),sp,keep,fun one => absurd (zero.symm.trans one) (by decide)⟩,
      .inl ⟨zero,b,j,path,tr,ret,flag,by omega⟩⟩
  | some G =>
    have physical : Won l I G t := finish.1
    have left : Won l I G b := base.result.1
    have right : Won l I G c := chosen.result.1
    obtain ⟨a,pa,_,_⟩ := left.shared left (baseAt x.p l)
    obtain ⟨f,pf,_,same⟩ := right.shared physical x.p
    have first := base.selected pa rfl (by cases l <;> rfl)
    have second := chosen.selected pf (by cases l <;> rfl) rfl
    obtain ⟨pairs,pick,nonce,label,siblings⟩ := bounds I G t bits valid.1 physical
    obtain ⟨st,calls,build,share,buf⟩ := built
    have arc : ArchiveAt h x.p l s t :=
      ⟨I,G,st,calls,build,share,buf,tree,valid.2,physical.links,physical.view⟩
    have leaf : (t.getMem 0x1100).toNat < 412 := by
      rw [frame 0x1100 (by unfold Safe; decide)]
      exact entry.req.toSaved.leaf
    have source : sourceBounds x.p l t pairs := ⟨nonce,label,prev.marks (fun _ => leaf)⟩
    exact ⟨⟨physical.pc,.inl physical.one,physical.base,keep,
      fun _ => ⟨frame _ (by unfold Safe; decide),pairs,pick⟩⟩,
      .inr ⟨physical.one,b,c,a,f,first,second,same,fresh,pairs,pick,⟨source,finish.2,arc⟩,siblings⟩⟩

theorem Builder.retained {h : Hash} {l : Layer} {s t : MachineState} {qs : List Query}
    (build : Builder h l s t qs) : Alias29.U2752.Retained.Kept s t := by
  obtain ⟨u,lead,built⟩ := build.cut
  apply Alias29.U2752.Retained.Kept.of_frame
  intro q hq
  have low := hq.1
  refine Eq.trans (built.fixed q (.inr (.inr (.inr low)))) ?_
  apply lead.mem <;> rintro rfl <;> exact absurd low (by decide)

#print axioms Builder.retained

/-- The classified native search and its judged offers refer to the same report. -/
def LowerOfferSplit (x : Paid) (l : Layer) (s : MachineState) (f : Hash)
    (t : MachineState) (qs : List Query) (P : Inputs → Prop := fun _ => True) : Prop :=
  ∃ (b : MachineState) (pre search : List Query) (I : Inputs) (tag : Option Heap)
      (offers : List (NativeOffer l I)),
    qs = pre ++ search ∧ Builder f l s b pre ∧ (∀ q ∈ pre, common q) ∧ HeapRows x.p l search ∧
    NativeOfferTape l I f H₀ search offers ∧ NativeOfferStatuses l I f (readTarget s) tag offers ∧
    (∀ o ∈ offers, Preserved s o.state) ∧
    offers.length ≤ Offers.credit l ∧ OfferCreditClock (Offers.credit l) offers ∧
    (tag.isSome = true ↔ t.getReg .x10 = 1) ∧ P I

theorem LowerOfferSplit.classified {P : Inputs → Prop} (split : LowerOfferSplit x l s h t qs P) :
    LowerPacketSplit x l s h qs := by
  obtain ⟨b,pre,search,_,_,_,eq,build,common,rows,_,_,_,_,_,_,_⟩ := split
  exact ⟨b,pre,search,eq,build,common,rows⟩

def LowerReportWithOffers (x : Paid) (l : Layer) (y : ℕ) (s : MachineState) (f : Hash)
    (P : Inputs → Prop) : Prop :=
  ∃ t i qs, Prefix image f (stop l) s t i ∧ TracePrefix f (stop l) s t i qs ∧
    i + Retry.allowance x.p l ≤ reportSteps l ∧ Report retryExtra x.p l s t ∧
    Preserved s t ∧ BankFrom x.old t ∧ heapAllowed x.p l qs ∧ AlignedAt f x l y s t qs ∧
    LowerOfferSplit x l s f t qs P

def LowerReturnsWithOffers (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s : MachineState) : Prop :=
  Launch x d w → Entry x d w l y u s → ∀ f : Hash,
    LowerReportWithOffers x l y s f (fun _ => True)

theorem lowerReportWithOfferInputsOfRecords {P : Inputs → Prop} (bounds : RecordBounds x.p l)
    (launch : Launch x d w) (entry : Entry x d w l y u s) (f : Hash)
    (choose : ∀ t qs, Builder f l s t qs → ∃ I, Source l I t ∧ P I) :
    LowerReportWithOffers x l y s f P := by
  obtain ⟨t,qs,I,build,shared,tree,top,prev,fresh,allow,generic,left,right,certificate⟩ :=
    entry.commonBuildClassifiedWith launch f choose
  obtain ⟨a,j,setup,empty,price,ready⟩ := build.setupSeek shared entry.counts
  obtain ⟨cs,room⟩ := ready.caller shared entry.req.pad
  have permit : OffersAt x.p l a := fun z fr => entry.callbackAllowed (ready.frame.trans fr)
  obtain ⟨tag,rs,v,offers,valid,run,ok,labelled,receipts,judges,frames,credit,creditClock,models⟩ :=
    together_with_judged_offers (P := fun q => row2752 q = some (addr (judgeIndex l) x.p))
      f tree ready.seek cs permit (shape_zero l) rfl (links_zero l) .empty zeroArchive
      (fun _ e => e) (fun _ fr => (entry.callbackClass (ready.frame.trans fr)).2)
  obtain ⟨b,base⟩ := left.run entry ready models
  obtain ⟨c,chosen⟩ := right.run entry ready models
  have frame := ready.frame.trans run.frame
  have banks := ready.banks.trans run.banks
  obtain ⟨rep,aligned⟩ := matchModels entry bounds frame (banks.incoming prev)
    (banks.lower fresh) shared.2.2 ⟨t,qs,build,shared,banks.buffer⟩ tree valid run.result base chosen
  obtain ⟨i,path,buildTrace,cap⟩ := build.path
  obtain ⟨k,search,searchTrace,cost⟩ := run.path
  have actual : TracePrefix f (stop l) s v ((4+i)+(j+k)) (qs ++ rs) := by
    simpa only [List.nil_append] using buildTrace.trans (empty.trans searchTrace)
  have flag : tag.isSome = true ↔ v.getReg .x10 = 1 := by
    have result := run.result
    cases tag with
    | none => simp [result.2.1]
    | some G => simp [result.1.one]
  have carry : (a.getMem 0x18f0).toNat = readTarget s :=
    congrArg BitVec.toNat (ready.frame _ (by unfold Safe; decide))
  rw [carry] at judges
  rw [ready.credit] at credit creditClock
  refine ⟨v,_,qs ++ rs,path.trans (setup.trans search),actual,?_,rep,frame,
    (entry.top.move build.retained).extend banks,
    allowJoin allow ok,aligned,⟨t,qs,rs,I,tag,offers,rfl,build,generic,
      fun q hq => ⟨ok q hq,labelled q hq⟩,receipts,judges,
      fun o mem => ready.frame.trans (frames o mem),credit,creditClock,flag,certificate⟩⟩
  have enough := Retry.request_room x.p l
  unfold Retry.allowance
  omega

theorem lowerReturnsWithOffersOfRecords (bounds : RecordBounds x.p l) :
    LowerReturnsWithOffers x d w l y u s := by
  intro launch entry f
  exact lowerReportWithOfferInputsOfRecords bounds launch entry f
    (fun _ _ build => ⟨_,build.physicalSource,trivial⟩)

theorem lowerReturnsClassifiedOfRecords (bounds : RecordBounds x.p l) :
    LowerReturnsClassified x d w l y u s := by
  intro launch entry f
  obtain ⟨t,i,qs,path,reads,cap,report,frame,bank,allowed,aligned,split⟩ :=
    lowerReturnsWithOffersOfRecords bounds launch entry f
  exact ⟨t,i,qs,path,reads,cap,report,frame,bank,allowed,aligned,split.classified⟩

theorem lowerReturnsOfRecords (bounds : RecordBounds x.p l) : LowerReturns x d w l y u s :=
  (lowerReturnsClassifiedOfRecords bounds).project

#print axioms matchModels
#print axioms LowerOfferSplit.classified
#print axioms lowerReportWithOfferInputsOfRecords
#print axioms lowerReturnsWithOffersOfRecords
#print axioms lowerReturnsClassifiedOfRecords
#print axioms lowerReturnsOfRecords
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
