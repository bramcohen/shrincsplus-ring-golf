import SignLogA5Choices2752
import SignLogOwnerIsolated2752
import SignHeadTransfer

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.Signer.Scan
open OwnerCodec (tip)
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (profile ownerRow SavedSlots Header Span)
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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Attached.Route (HeadTrail OwnerInputs)
open PathWire (profile ownerRow observed Linked Siblings MenuLinks)
open Reveal.Opening (Row half quarter record)
open Stores.OwnerOffer (Pair regs query)
open Stores.OwnerOffer.Callback (Done)
open Issue.Opening (Typed)
def menuBounds (t : MachineState) : Prop :=
  (OwnerCodec.bytes (record t (Row.half.sibling t (t.getReg .x17)))).toNat < 2^121 * 131 ∧
  (OwnerCodec.bytes (record t (Row.quarter.sibling t (half t)))).toNat < 2^121 * 131 ∧
  (t.getWord32 (quarter t + 48)).toNat < 5

theorem menuBounds.opening {s : MachineState} {r : ℕ} {ps : Lower.Pairs}
    (bounds : menuBounds (tip r ps s)) (choices : nextBank .ht0 s) :
    HeadTrail.Opening (tip r ps s) :=
  ⟨bounds.1,bounds.2.1,bounds.2.2,tipChoices choices r ps⟩

def Paid.rowIndex (x : Paid) := ownerRow x.a (profile x.p)
def Paid.paths (x : Paid) (s : MachineState) := observed (profile x.p) x.rowIndex s

structure ChosenOffer (x : Paid) (s t : MachineState) : Prop where
  pair : Pair (regs s)
  links : Linked (profile x.p) x.rowIndex s
  menu : MenuLinks (tip x.rowIndex (x.paths s) s)
  small : Siblings (profile x.p) x.rowIndex (x.paths s) s
  bounds : menuBounds (tip x.rowIndex (x.paths s) s)
  done : Done (OwnerFinish.tree (PathWire.owner (profile x.p))) s t (x.h (query s))
  hit : t.getReg .x10 = 1

theorem Front.typed {x : Paid} {d w u s a b l r t v : MachineState} {y : ℕ}
    (f : Front x d w y u s a b) (launch : Launch x d w) (init : nextBank .ht0 x.v)
    (left : OwnerInputs a l) (right : OwnerInputs b r)
    (lh : highFrame a l) (rh : highFrame b r)
    (first : ChosenOffer x l t) (second : ChosenOffer x r v) :
    Typed t ∧ Typed v := by
  have ring := f.ringFields (profile x.p)
  obtain ⟨physical,model⟩ := f.choicePair init lh rh
  have bounds := f.sources launch ring left (first.bounds.opening physical)
  exact ⟨((f.saved launch).menu left).typed (hash := x.h) (f.header left) first.done
      first.hit first.pair first.links first.menu first.small (bounds.ranges _),
    (f.pair.prepared.move right).typed (hash := x.h) second.pair second.links second.menu
      second.small (f.modelFields ring right) (second.bounds.opening model) second.done second.hit⟩
end

#print axioms Front.typed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
