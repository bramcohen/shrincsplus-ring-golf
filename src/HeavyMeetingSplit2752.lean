import HeavyMeetingArrival2752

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

theorem incoming_iff (l : Fin q) :
    l ∈ incoming k a r z ↔ ∃ i : Fin 4, a l ∈ arrival k r (4*z.val+i.val) := by
  simp only [incoming,hits,mem_filter,mem_univ,true_and,physical,block_arrivals,mem_biUnion]

theorem starts_in (l : ↥(labels k a r z)) :
    l.val ∈ incoming k a r z ↔ (draw k a r z l).1 ≠ 0 := by
  rw [incoming_iff]
  simp_rw [← enter_iff k a r z l]
  constructor
  · rintro ⟨i,h⟩
    rw [h]
    exact Fin.succ_ne_zero _
  intro hn
  let d := (draw k a r z l).1
  have pos : d.val ≠ 0 := fun h => hn (Fin.ext h)
  exact ⟨⟨d.val-1,by omega⟩,Fin.ext (show d.val = d.val-1+1 by omega)⟩

theorem labels_eq :
    labels k a r z = initial k a r z ∪ incoming k a r z := by
  ext l
  rw [mem_union]
  constructor
  · intro h
    rw [← show (draw k a r z ⟨l,h⟩).1 = 0 ↔ l ∈ initial k a r z from zero_iff k a r z ⟨l,h⟩,
      show l ∈ incoming k a r z ↔ (draw k a r z ⟨l,h⟩).1 ≠ 0 from starts_in k a r z ⟨l,h⟩]
    exact em _
  rintro (h|h)
  · simp only [initial,hits,visit,mem_filter,mem_univ,true_and] at h
    exact present (Event.tapes k a) (Event.path k r) (4*z.val) (l:=l) (i:=0) (by decide) h
  obtain ⟨i,hi⟩ := (incoming_iff k a r z l).mp h
  have e : (Event.path k (a l)).site (4*z.val+i.val+1) =
      (Event.path k r).site (4*z.val+i.val+1) := (mem_filter.mp hi).2.2
  rw [Nat.add_assoc] at e
  exact present (Event.tapes k a) (Event.path k r) (4*z.val) (l:=l) (i:=i.val+1) (by omega) e

theorem separate : Disjoint (initial k a r z) (incoming k a r z) := by
  refine disjoint_left.mpr fun l h g => ?_
  have u : l ∈ labels k a r z := by rw [labels_eq]; exact mem_union_left _ h
  exact (starts_in k a r z ⟨l,u⟩).mp g ((zero_iff k a r z ⟨l,u⟩).mpr h)

theorem label_count :
    (labels k a r z).card = number k a r z.val + arrived k a r z := by
  rw [labels_eq,card_union_of_disjoint (separate k a r z)]
  rfl

#print axioms incoming_iff
#print axioms starts_in
#print axioms labels_eq
#print axioms separate
#print axioms label_count
end Meeting
end
end Uniform2752.Heavy.Middle
