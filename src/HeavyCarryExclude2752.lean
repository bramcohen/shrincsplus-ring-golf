import HeavyCarryPast2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Carry
open _root_.Uniform2752.Spill (hits)

open Recovery
variable {l : Timeline} {N : Fin 5} {f : Setting} {xs : List Arc} {ys : List Marker}
  {m : ℕ} (pos : Recovery.Positions l N f xs ys m)
  (z : Fin 11) (i : Recovery.Rank l f z)

def priorSlots := univ.filter fun a => pos.entry z a < pos.entry z i

def old (o : Labels l f q) :=
  univ.image fun a : Fin (l z).fromState.1.val => o z (.inl a)

def earlier (o : Labels l f q) :=
  (priorSlots pos z i).image fun a => o z (.inr (.inl a))

def excluded (o : Labels l f q) := old z o ∪ earlier pos z i o

theorem count (o : Labels l f q) :
    (excluded pos z i o).card = (l z).fromState.1.val + (priorSlots pos z i).card := by
  have dis : Disjoint (old z o) (earlier pos z i o) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨w,_,eq⟩ := mem_image.mp hb
    cases (o z).injective eq
  rw [excluded,card_union_of_disjoint dis,old,earlier,card_image_of_injective,
    card_image_of_injective,card_univ,Fintype.card_fin]
  all_goals
    intro a b e
    simpa using (o z).injective e

theorem fresh_name (o : Labels l f q) : o z (.inr (.inl i)) ∉ excluded pos z i o := by
  intro bad
  rcases mem_union.mp bad with hi | hi
  · obtain ⟨a,_,e⟩ := mem_image.mp hi
    cases (o z).injective e
  obtain ⟨a,ha,e⟩ := mem_image.mp hi
  have eq : a = i := by simpa using (o z).injective e
  exact (mem_filter.mp ha).2.ne (congrArg (pos.entry z) eq)

theorem old_eq (h : Reference q k j l f) (p : Orders l f) :
    old z (h.listing.names p) = Meeting.initial k h.a h.r z := by
  ext a
  rw [old,mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩
    exact (h.entering z u).property
  intro ha
  obtain ⟨u,hu⟩ := (h.entering z).surjective ⟨a,ha⟩
  exact ⟨u,mem_univ _,congrArg Subtype.val hu⟩
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.count
#print axioms MarkerTerms.Paid.Carry.fresh_name
#print axioms MarkerTerms.Paid.Carry.old_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
