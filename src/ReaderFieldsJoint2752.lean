import ReaderFieldsModel2752
import ReaderFieldsDigits2752
import ReaderFieldsLow2752

/-! Compare all 110 saved triples on actual callback states. See R9aFields2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer lower selected_record selectedWords)
open Attached.Route (HeadTrail FixedHead HeadFrame)
open Attached.Route.HeadTrail (fieldOf triple_mark)
open Attached.Route.LowerCall (parent)
open Stores.UpperOffer.Callback (Completed Back)
open Signer.PackValue (triple)
open PathWire (Prior Span)
open PathWire.Selected (Offer)
open Issue (Prefix TracePrefix ownerStop)
open Uniform2752.Digest (Place)
open Alias29.Contest.SaltWire (Salt)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {p q : Place} {d e s t : MachineState}

def callbackPairAt (l : Layer) (u v : MachineState) : Prop :=
  ∃ left right a, Completed (parent l) left u a ∧ Back (parent l) u 1 ∧
    Completed (parent l) right v a ∧ Back (parent l) v 1 ∧
    ∀ j, j < Attached.count l → selectedWords l u v j

theorem Front.callbackTrail {x : Paid} {w u z a b : MachineState} {y : ℕ}
    (f : Front x d w y u z a b) (k : Held a b s t) :
    ∃ pr : Prior x.p d s, pr.call2 = w ∧ pr.ring = z ∧ HeadTrail pr := by
  obtain ⟨pr,call,ring,trail,_⟩ := f.trail
  have za : Span z a := fun r lo hi => f.pair.first.storage r (.inl (.inr ⟨lo,hi⟩))
  have frame : HeadFrame z a := fun r hr => f.pair.first.storage r (.inr hr)
  have last : Span a s := fun r lo hi => k.left r (by omega)
  exact ⟨(pr.move za).move last,call,ring,(trail.move za frame).move last k.left.head⟩

theorem upper_pair {pr : Prior p d s} {qr : Prior q e t}
    (left : HeadTrail pr) (right : HeadTrail qr)
    (pairs : ∀ l, callbackPairAt l (pr.first (lower l)) (qr.first (lower l)))
    (i : ℕ) (lo : 69 ≤ i) (hi : i < 134) : triple s.mem i = triple t.mem i := by
  have one (l : Layer) (j : ℕ) (hj : j < Attached.count l) :
      triple s.mem (fieldOf l+j) = triple t.mem (fieldOf l+j) := by
    obtain ⟨_,_,_,c,hc,b,hb,cells⟩ := pairs l
    rw [triple_mark left l hj,triple_mark right l hj,
      selected_record c hc b hb j hj (cells j hj)]
  by_cases a : i < 91
  · have eq := one .ht0 (i-69) (by simp only [Attached.count]; omega)
    rwa [show fieldOf .ht0 + (i-69) = i by simp only [fieldOf]; omega] at eq
  by_cases b : i < 112
  · have eq := one .ht1 (i-91) (by simp only [Attached.count]; omega)
    rwa [show fieldOf .ht1 + (i-91) = i by simp only [fieldOf]; omega] at eq
  have eq := one .ht2 (i-112) (by simp only [Attached.count]; omega)
  rwa [show fieldOf .ht2 + (i-112) = i by simp only [fieldOf]; omega] at eq

structure LowRun (h : Hash) (k : Fin 4) (z s : MachineState) (qs : List Query) : Prop where
  run : ∃ u v n r (sa : Salt), Prefix image h ownerStop z v n ∧
    TracePrefix h ownerStop z v n qs ∧ Offer u v k r h sa ∧ FixedHead s u

theorem saved_pair {pr : Prior p d s} {qr : Prior q e t}
    (left : HeadTrail pr) (right : HeadTrail qr)
    (pairs : ∀ l, callbackPairAt l (pr.first (lower l)) (qr.first (lower l)))
    {h g : Hash} {k : Fin 4} {z : MachineState} {qs rs : List Query}
    (a : LowRun h k z s qs) (b : LowRun g k z t rs)
    (common : ∀ r ∈ qs, r ∈ rs → h r = g r)
    (i : ℕ) (hi : OwnerFinish.Reads.savedSlot i) : triple s.mem i = triple t.mem i := by
  unfold OwnerFinish.Reads.savedSlot at hi
  by_cases early : i < 48
  · obtain ⟨_,_,_,_,_,pl,tl,ol,fl⟩ := a.run
    obtain ⟨_,_,_,_,_,pr',tr,orr,fr⟩ := b.run
    exact CapIssue.Writer.low_projection pl tl pr' tr common ol orr fl fr i (by omega)
  exact upper_pair left right pairs i (by omega) (by omega)

#print axioms Front.callbackTrail
#print axioms upper_pair
#print axioms saved_pair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
