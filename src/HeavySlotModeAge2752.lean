import HeavySlotModePick2752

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

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (W : Book X) (k : Fin 3) (l : Timeline) (N : Fin 5) (x : Core k)
  (f free : Setting) (B : Finset (Index k l N q))
  (h : ↥B → Reference q k W.layout.first.val l f) (T : Finset (↥B × Orders l f))
  (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))

variable (b : X → ℚ) (R : Finset X) (near : Bool)

open Paid.Recovery
open Paid.Carry
open Visits
variable (A : Finset X) {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
  (u : Log.Budget W.allowedEdge b W.edge R A (J.image names))
  (tested : (Fin m → Fin q) → Fin q → Bool)
  (release : ↥T → Fin m → ℕ) (start : ↥T → Fin q → ℕ)
namespace Run
variable (data : Rows k W.layout.first.val l N x f B h T S v y s d t)
variable {xs : List Arc} {ys : List Marker} (pos : Positions l N f xs ys m)
  (read : Decodes k W.layout.first.val l N f B h T J names pos)
  (mark : Option (Fin m))
open NearArc Target
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
variable (e : Enumerated xs) (small : ∀ z ∈ ys, Contacts.Sieve.Small.inside z)
variable (ord : Fin m ≃ ↥(A ∪ R))
variable (M : Fin 11 → Words.Mask) (cs : List (Code X))
variable (hj : W.layout.first.val < 36)
variable (pick : Chosen W k l N x f free B h T R near A J names pos mark ord hj)

theorem triple_ages : ∀ zs ∈ triples, ∀ a ∈ zs, a.1.val ≤ 1 := by
  decide +kernel

include pick
theorem chosen_age (I : Uniform2752InteriorBandRates.Inputs)
    (start_eq : W.layout.first.val = I.j) (tr : I.triple = true → xs ∈ triples)
    (r : Fin m) (hr : mark = some r) :
    ∃ a, (W.layout.atSite (ord r).val).role.date = I.j+1+a ∧ a ≤ if I.triple then 1 else 5 := by
  rcases pick with ⟨none,_⟩|⟨i,eq,_,_,group⟩
  · rw [none] at hr
    contradiction
  have same := Option.some.inj (hr.symm.trans eq)
  subst r
  refine ⟨(xs.get i).1.val,?_,?_⟩
  · rw [← start_eq]
    exact group.date
  split
  · rename_i ht
    exact triple_ages xs (tr ht) _ (List.get_mem xs i)
  omega

theorem chosen_status :
    Status W k l N x f B h T near J names pos mark
      (fun w => (W.layout.atSite (ord w).val).role.date) := by
  rcases pick with ⟨eq,hn,empty,_⟩|⟨i,eq,hn,_,group⟩
  · exact .inl ⟨eq,hn,empty⟩
  exact .inr ⟨.inl i,(xs.get i).1,eq,hn,group⟩

theorem chosen_place (sorted : ByDate W R A ord) (entries : EntryDates W l N f y R A pos ord) :
    Placement k W.layout.first.val l N f B h T J names pos := by
  rcases pick with ⟨_,_,empty,_⟩|⟨i,_,_,_,group⟩
  · exact .inl empty
  exact placement W k l N x f B h T y J names pos (.inl i) (xs.get i).1
    (fun w => (W.layout.atSite (ord w).val).role.date) group sorted entries
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.triple_ages
#print axioms MarkerTerms.Menus.Book.Run.chosen_age
#print axioms MarkerTerms.Menus.Book.Run.chosen_status
#print axioms MarkerTerms.Menus.Book.Run.chosen_place
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
