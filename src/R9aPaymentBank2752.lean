import SignLogLowerReturnDone2752

/-! See docs/reduction/R9aPaymentSearch2752.md. -/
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

/-- Keep the actual prefix and the aligned searches at this report's endpoint. -/
structure Search (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s t : MachineState) : Prop where
  entry : Entry x d w l y u s
  path : ∃ i, Prefix image x.h (stop l) s t i ∧
    i + Retry.allowance x.p l ≤ reportSteps l
  report : Report retryExtra x.p l s t
  kept : Preserved s t
  top : BankFrom x.old t
  aligned : ∃ qs, heapAllowed x.p l qs ∧ Aligned x l y s t qs

theorem search (launch : Launch x d w) (inc : incoming x d w l y u) :
    ∃ s t, Search x d w l y u s t := by
  obtain ⟨s,e⟩ := entryOfIncoming launch inc
  obtain ⟨t,i,qs,pre,room,rep,keep,top,allowed,both⟩ :=
    lowerReturns x d w l y u s launch e x.h
  exact ⟨s,t,e,⟨i,pre,room⟩,rep,keep,top,qs,allowed,both⟩

theorem Search.compare (r : Search x d w l y u s t) :
    MatchReport x.h x.v t l y x.p (baseAt x.p l) (chosenAt x.p l) := by
  obtain ⟨_,_,a⟩ := r.aligned
  rcases a with ⟨zero,b,j,pre,_,pc,status,cap⟩ | ⟨one,b,c,k,f,left,right,cells,_⟩
  · have fail := base_zero pre pc status cap
    exact ⟨fun hit => (fail hit).elim,fun _ => zero⟩
  · refine ⟨fun _ => ⟨one,?_,fun _ _ route _ =>
      same_target r.entry.req r.report one right (right.cells cells) route⟩,
      fun miss => (miss left.finish.1).elim⟩
    rw [right.finish.2.1,left.finish.2.1]
    exact fun _ m => m

theorem Search.selected (r : Search x d w l y u s t) (one : t.getReg .x10 = 1) :
    nextBank l t ∧ PathWire.Span s t ∧ HeadFrame s t ∧
      ∃ pairs, Picked x.p l pairs t ∧
        (sourceBounds x.p l t pairs ∧ SelectedUpper x.h l t ∧ ArchiveAt x.h x.p l s t) ∧
        PathWire.LowerSiblings x.p (lower l) pairs t := by
  obtain ⟨_,_,a⟩ := r.aligned
  rcases a with ⟨zero,_⟩ | ⟨_,_,_,_,_,_,_,_,bank,bounds⟩
  · exact absurd (zero.symm.trans one) (by decide)
  · refine ⟨bank,fun q lo hi => r.kept q (.inr (.inr (.inl (by omega)))),?_,bounds⟩
    intro q hq
    unfold HeadWord at hq
    exact r.kept q (.inr (.inr (.inl (by omega))))

theorem Search.counts (r : Search x d w l y u s t) : HasCounts t :=
  r.kept.counts r.entry.counts

#print axioms search
#print axioms Search.compare
#print axioms Search.selected
#print axioms Search.counts
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
