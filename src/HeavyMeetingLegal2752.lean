import HeavyMeetingForce2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

open Paths Reentry.LargePort.MiddleBook
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket) (z : Fin 11)
open Reentry.MiddleBand
open _root_.Uniform2752.Spill (hits)
variable (f : Option (Fin 4)) (F : Finset (Fin q))

theorem Forced.legal (h : Forced k a r z f F) (v : WordTariff.Data) :
    Words.legal (WordTariff.inputs v k z) (number k a r z.val) (number k a r (z.val+1))
      (arrived k a r z) f := by
  have sub := Forced.sub k a r z f F h
  refine ⟨h.size ▸ card_le_card sub,outgoing_le k a r z,?_,?_⟩
  · intro i eq
    subst f
    have pos : 0 < F.card := by rw [h.size]; decide
    obtain ⟨l,hl⟩ := card_pos.mp pos
    exact supported k r z i (a l) (h.at_turn l hl)
  intro empty
  change WordTariff.support k z = ∅ at empty
  change (incoming k a r z).card = 0
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro l hl
  obtain ⟨i,hi⟩ := (incoming_iff k a r z l).mp hl
  have hs := supported k r z i (a l) hi
  rw [empty] at hs
  exact notMem_empty _ hs

theorem ordinary_start (l : ↥(labels k a r z)) (hl : l.val ∈ incoming k a r z) :
    (draw k a r z l).1 ∈ (WordTariff.support k z).image enter := by
  obtain ⟨i,hi⟩ := (incoming_iff k a r z l.val).mp hl
  exact mem_image.mpr ⟨i,supported k r z i (a l.val) hi,((enter_iff k a r z l i).mpr hi).symm⟩

#print axioms Forced.legal
#print axioms ordinary_start
end Meeting
end
end Uniform2752.Heavy.Middle
