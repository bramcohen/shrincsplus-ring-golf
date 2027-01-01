import ReaderInstalledHit2752
import SignLogTraceReplay2752

/-! The actual receipt supplies a full trace and upper callback trail.
ReaderInstalledProducer2752 §18. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer lower selectedWords)
open Attached.Route (HeadTrail HeadFrame)
open PathWire (Prior Span profile)
open Issue (Prefix TracePrefix ownerStop)
open Signer.PackValue (triple)
open Uniform2754.Compiler.Tape.ReaderService (TicketRow)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

theorem receiptTrace {h : Hash} {cut : MachineState → Prop} {t : MachineState}
    {n : ℕ} {s : MachineState} (p : Prefix image h cut s t n) :
    ∃ qs, TracePrefix h cut s t n qs := by
  induction n generalizing s with
  | zero =>
    obtain rfl := p.zero
    exact ⟨[],TracePrefix.refl⟩
  | succ n ih =>
    obtain ⟨go,i,op,cs⟩ := p.split
    rcases cs with ⟨rfl,mode,valid⟩ | ⟨u,step⟩
    · have first := Prefix.hash (im := image) (h := h) go op mode valid
      obtain ⟨qs,tail⟩ := ih (first.cancel p)
      rw [Nat.succ_eq_add_one,Nat.add_comm n 1]
      exact ⟨_,(TracePrefix.hash go op mode valid).trans tail⟩
    · have first := Prefix.ordinary (im := image) (h := h) go op step
      obtain ⟨qs,tail⟩ := ih (first.cancel p)
      rw [Nat.succ_eq_add_one,Nat.add_comm n 1]
      exact ⟨_,(TracePrefix.ordinary go op step).trans tail⟩

theorem sameCallback {h : Hash} {l : Layer} {u : MachineState}
    (chosen : SelectedUpper h l u) : callbackPairAt l u u := by
  obtain ⟨s,_,done,back⟩ := chosen
  refine ⟨s,s,_,done,back,done,back,?_⟩
  intro j _
  cases l with
  | ht2 => exact ⟨rfl,rfl,rfl,rfl⟩
  | ht1 => exact ⟨rfl,rfl,rfl⟩
  | ht0 => exact ⟨rfl,rfl,rfl⟩

variable {x : Paid} {s i : MachineState}

theorem ReturnedOffer.savedTrail (out : ReturnedOffer x s i) :
    ∃ d (pr : Prior x.p d s), HeadTrail pr ∧
      ∀ l, callbackPairAt l (pr.first (lower l)) (pr.first (lower l)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := out
  obtain ⟨d,w,y,u,z,a,b,launch,f,ready,t,_,_,k,_,_,_⟩ := sel
  obtain ⟨pr,_,_,trail,_,stages,_⟩ := f.headPrior launch ready
  have za : Span z a := fun q lo hi => f.pair.first.storage q (.inl (.inr ⟨lo,hi⟩))
  have frame : HeadFrame z a := fun q hq => f.pair.first.storage q (.inr hq)
  have last : Span a s := fun q lo hi => k.left q (by omega)
  refine ⟨d,(pr.move za).move last,(trail.move za frame).move last k.left.head,?_⟩
  intro l
  cases l with
  | ht0 => exact sameCallback stages.zero.call
  | ht1 => exact sameCallback stages.one.call
  | ht2 => exact sameCallback stages.two.call

theorem ReturnedOffer.savedIff (out : ReturnedOffer x s i) (row : TicketRow)
    (prof : row.profile = profile x.p) :
    SavedLink row x.h s ↔ ∀ j hj, row.saved j hj = (triple s.mem j).toNat := by
  refine ⟨fun link => link.read,?_⟩
  intro stored
  obtain ⟨d,pr,trail,pairs⟩ := out.savedTrail
  have offer := out.offer
  obtain ⟨_,_,_,z,_,_,_,_,_,n,m,pre,post,_⟩ := out
  obtain ⟨qs,tr⟩ := receiptTrace pre
  obtain ⟨rs,ts⟩ := receiptTrace post
  have run : LowRun x.h row.profile z s (qs ++ rs) := by
    rw [prof]
    exact ⟨⟨s,i,n+m,x.rowIndex,x.r,pre.trans post,tr.trans ts,offer,fun _ _ _ _ => rfl⟩⟩
  exact ⟨x.p,x.p,d,d,s,pr,pr,x.h,z,qs ++ rs,qs ++ rs,trail,trail,pairs,run,run,
    fun _ _ _ => rfl,stored⟩

#print axioms receiptTrace
#print axioms sameCallback
#print axioms ReturnedOffer.savedTrail
#print axioms ReturnedOffer.savedIff
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
