import SignLogA5Choices2752
import SignLogOwnerIsolated2752
import SignHeadTransfer

/-! Actual owner path and head sources. See SignLogA5Slots2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (profile ownerRow SavedSlots Header Span)
open OwnerCodec (tip)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {x : Paid} {d w u s a b t : MachineState} {y : ℕ}

theorem Launch.ownerRowWord (launch : Launch x d w) :
    d.getMem 4368 = HT3.word (ownerRow x.a (profile x.p)) := by
  have paid := x.paying
  have base := (paid.keep .x2 (by decide)).trans x.scan.target.state
  have raw : x.t.getMem 4160 = x.a.extractLsb' 0 64 :=
    (paid.memory _).trans ((LogCap.call x.scan).answer x.a 0 (by decide))
  obtain ⟨v,prior,_⟩ := Stores.to_attached paid.pc base
  have row := (PathWire.owner_words paid.pc base prior paid.args raw).2
  rw [Stores.attached_eq paid.pc base prior] at row
  rw [Stores.attached_eq' paid.pc base launch.decode]
  exact row

theorem Front.saved (f : Front x d w y u s a b) (launch : Launch x d w) :
    SavedSlots (profile x.p) (ownerRow x.a (profile x.p)) a := by
  have slots : SavedSlots (profile x.p) (ownerRow x.a (profile x.p)) s := by
    refine ⟨(f.ring.fields _ (by unfold Attached.Route.Fields; decide)).trans
      launch.hit.coords.number,?_,(f.ring.fields _ (by unfold Attached.Route.Fields; decide)).trans
      launch.ownerRowWord,f.stored,?_⟩
    · rw [f.ring.cursor,Attached.Route.owner_cursor]
    · intro i
      exact (f.ring.extra _ (.inl (.inr (.inr (.inl (.inr ⟨i,rfl⟩)))))).trans (launch.pads i)
  exact slots.seek f.pair.first.ready f.pair.first.storage

theorem Front.header (f : Front x d w y u s a b) (keep : OwnerInputs a t) :
    Header t := by
  have start : Header a := by
    apply Header.of_seek f.pair.first.ready
    apply f.ring.table.transfer
    intro q lo _
    exact f.pair.first.storage q (.inl (.inl (.inr (.inr (by omega)))))
  refine start.move (start.table.transfer ?_) ?_
  · intro q lo _
    exact keep q (by omega)
  · intro q hq
    apply keep
    rcases hq with rfl|rfl <;> decide

theorem Front.sources (f : Front x d w y u s a b) (launch : Launch x d w)
    (ring : RingFields (profile x.p) a) (keep : OwnerInputs a t)
    {r : ℕ} {ps : Lower.Pairs} (opening : HeadTrail.Opening (tip r ps t)) :
    OwnerFinish.SourceBounds (profile x.p) (tip r ps t) := by
  obtain ⟨pr,_,_,trail,data,marks⟩ := f.trail
  have span : Span s a := fun q lo hi => f.pair.first.storage q (.inl (.inr ⟨lo,hi⟩))
  have frame : HeadFrame s a := fun q hq => f.pair.first.storage q (.inr hq)
  have first := trail.move span frame
  have earlier := first.earlier_of_bounds (profile x.p) (ring 1 (.inl rfl))
    (fun i lo hi => ring i (.inr ⟨lo,hi⟩)) marks
  have next := first.move (t := t) (fun q lo hi => keep q (by omega)) keep.head
  exact next.sources ⟨data.pads,data.top,data.nonce,data.first⟩ launch.hit
    (keep.earlier earlier) opening

theorem Front.modelFields (f : Front x d w y u s a b)
    (ring : RingFields (profile x.p) a) (keep : OwnerInputs b t) :
    RingFields (profile x.p) t := by
  intro i hi
  rw [keep.triple i (by omega),f.pair.fixed i (by omega) (by omega) (by omega)]
  exact ring i hi

#print axioms Launch.ownerRowWord
#print axioms Front.saved
#print axioms Front.header
#print axioms Front.sources
#print axioms Front.modelFields
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
