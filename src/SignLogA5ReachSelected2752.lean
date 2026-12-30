import SignLogA5ReachReload2752
import SignLogA5Typed2752

/-! A local selected return uses just two saved words and a header. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached.Route (OwnerInputs Ring)
open PathWire (profile owner ownerStart Header owner_room observed_top)
open Issue.Opening (SelectedReturn)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {x : Paid} {a d R s t : MachineState}

def OnSelected (x : Paid) (a : MachineState) : Prop :=
  ∀ {s t}, Held a a s s → ChosenOffer x s t → SelectedReturn t

theorem decodedRow (decode : Steps image x.t 310 424 d) :
    d.getMem 4368 = HT3.word x.rowIndex := by
  have paid := x.paying
  have base := (paid.keep .x2 (by decide)).trans x.scan.target.state
  have raw : x.t.getMem 4160 = x.a.extractLsb' 0 64 :=
    (paid.memory _).trans ((LogCap.call x.scan).answer x.a 0 (by decide))
  obtain ⟨v,prior,_⟩ := Stores.to_attached paid.pc base
  have row := (PathWire.owner_words paid.pc base prior paid.args raw).2
  rw [Stores.attached_eq paid.pc base prior] at row
  rw [Stores.attached_eq' paid.pc base decode]
  exact row

theorem onSelected (decode : Steps image x.t 310 424 d)
    (ring : Ring LogCap.extra x.old d x.p x.n x.k R)
    (init : LogCap.FirstSeek x.p R a) : OnSelected x a := by
  intro s t held offer
  have keep := held.left
  have header : Header s := by
    have start : Header a := by
      apply Header.of_seek init.start.ready
      apply ring.table.transfer
      intro q lo _
      exact init.start.storage q (.inl (.inl (.inr (.inr (by omega)))))
    refine start.move (start.table.transfer ?_) ?_
    · intro q lo _
      exact keep q (by omega)
    · intro q hq
      apply keep
      rcases hq with rfl|rfl <;> decide
  have index : s.getMem 4368 = HT3.word x.rowIndex :=
    (keep 4368 (by decide)).trans ((init.start.ready.fields 4368 (by decide) (by decide)).trans
      ((ring.fields 4368 (by unfold Attached.Route.Fields; decide)).trans (decodedRow (x := x) decode)))
  have cursor : s.getMem 0x1908 = HT3.dst (ownerStart (profile x.p)) := by
    rw [keep 0x1908 (by decide),init.start.ready.saved 0x1908 (by decide) (by decide) (by decide),
      ring.cursor,Attached.Route.owner_cursor]
  have route : OwnerFinish.Route (owner (profile x.p)) x.rowIndex (ownerStart (profile x.p))
      (x.paths s) s := by
    unfold Paid.paths
    refine ⟨index,cursor,owner_room _,?_,?_,offer.links.trail offer.pair,
      fun _ j => offer.links.high offer.pair j,header.table.owner _⟩ <;> rw [observed_top]
  obtain ⟨hit,good⟩ := offer.done.selected_iff.mp offer.hit
  have back := OwnerFinish.returned offer.done hit good route
  obtain ⟨valid,_⟩ := offer.menu.opening header offer.links offer.pair
  have ready := OwnerFinish.ready offer.done (OwnerFinish.selected offer.done hit good).2 valid
  exact ⟨_,_,_,_,back,PathWire.total _,ready⟩

#print axioms decodedRow
#print axioms onSelected
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
