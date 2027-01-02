import HeavyCarryEarlier2752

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
variable (l : Timeline) (N : Fin 5) (x : Core k)
variable (f : Setting) (B : Finset (Index k l N q)) (h : ↥B → Reference q k j l f)
  (T : Finset (↥B × Orders l f))
variable (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))
  {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
variable {xs : List Arc} {ys : List Marker} (pos : Recovery.Positions l N f xs ys m)
  (data : Rows k j l N x f B h T S v y s d t)
  (read : Decodes k j l N f B h T J names pos)

def earlierMarks (a : Pick xs ys) := univ.filter fun u => pos.marker u < pos.marker a

def refused (a : Pick xs ys) (p : ↥T) :=
  (earlierMarks l N f pos a).image fun u => names p (pos.marker u)

include read in
theorem inject_marks (p : ↥T) (hp : p ∈ J) :
    Function.Injective (fun a => names p (pos.marker a)) := by
  obtain ⟨e,_,he⟩ := read.marker p hp
  intro a b eq
  exact e.injective ((he a).trans (eq.trans (he b).symm))

include read in
theorem marker_count (a : Pick xs ys) (p : ↥T) (hp : p ∈ J) :
    (refused k l N f B T names pos a p).card = (earlierMarks l N f pos a).card :=
  card_image_of_injective _ (inject_marks k j l N f B h T J names pos read p hp)

include read in
theorem marker_fresh (a : Pick xs ys) (p : ↥T) (hp : p ∈ J) :
    names p (pos.marker a) ∉ refused k l N f B T names pos a p := by
  intro bad
  obtain ⟨u,hu,eq⟩ := mem_image.mp bad
  have same := inject_marks k j l N f B h T J names pos read p hp eq
  exact (mem_filter.mp hu).2.ne (congrArg pos.marker same)

theorem marker_local (a : Pick xs ys) (p w : ↥T)
    (eq : Donor.Log.pre (pos.marker a).val (names p) = Donor.Log.pre (pos.marker a).val (names w)) :
    refused k l N f B T names pos a p = refused k l N f B T names pos a w := by
  unfold refused
  apply image_congr
  intro u hu
  exact Donor.Log.earlier_eq eq (mem_filter.mp hu).2
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.inject_marks
#print axioms MarkerTerms.Paid.Carry.marker_count
#print axioms MarkerTerms.Paid.Carry.marker_fresh
#print axioms MarkerTerms.Paid.Carry.marker_local
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
