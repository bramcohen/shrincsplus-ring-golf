import HeavySlotBoundary2752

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

def FirstRoles (ord : Fin m ≃ ↥(A ∪ R)) :=
  ∀ a, ∃ i, (W.layout.atSite (ord (pos.marker a)).val).role = .first W.layout.first i ∧
    i.val = pickAge xs ys a

include data e small in
theorem at_front (group : Boundary W k l N x f B h T t b R A J names u pos)
    (roles : FirstRoles W l N f R A pos u.p)
    (p : ↥T) (hp : p ∈ J) (pin : Pins W k l N f B T t R A pos u.p p)
    (a : Pick xs ys) :
    Front W k l N f B h T t b R A J names u p (pos.marker a) := by
  obtain ⟨i,role,hi⟩ := roles a
  obtain ⟨lo,up,strict,last⟩ := pick_coordinate e small a
  refine ⟨i,role,coordX xs ys a,lo,by rw [hi]; exact up,?_,?_,?_⟩
  · rw [hi]
    exact (pin a).2
  · rw [hi]
    exact strict
  intro endpt
  rw [hi] at endpt
  obtain ⟨r,rfl,nr⟩ := last endpt
  exact at_boundary W k l N x f B h T S v y s d t b R A J names u data pos e group p hp r nr i hi
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.at_front
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
