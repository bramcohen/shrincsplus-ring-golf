import HeavyTieMixed2752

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
variable (slots : Slots W k l N f B h T y t b R near A J names u pos mark)
variable (loc : W.Located k l N f B T t b R A J names u)
variable (tab : Table W k l N f B h T t b R A J names u pos)

include read slots loc tab in
theorem both_regular (p : ↥T) (hp : p ∈ J) (r w : Fin m)
    (left : Regular (W.layout.atSite (u.p r).val) W.layout.first)
    (right : Regular (W.layout.atSite (u.p w).val) W.layout.first)
    (day : u.date r = u.date w) (eq : names p r = names p w) : r = w := by
  have point : (W.layout.atSite (u.p r).val).point = (W.layout.atSite (u.p w).val).point := by
    rw [← loc.pointAt p hp r,← loc.pointAt p hp w,eq,day]
  have dates := (loc.date r).symm.trans (day.trans (loc.date w))
  obtain ⟨a,ha⟩ := left.1
  obtain ⟨c,hc⟩ := right.1
  have same := Tips.same_point _ _ _ _ a c (loc.physical p hp r) (loc.physical p hp w)
    ha hc dates point
  by_cases empty : (W.layout.atSite (u.p r).val).role.root = Option.none
  · have arr : (W.layout.atSite (u.p r).val).role = .arrival a := by
      rcases ha with h|h|h|⟨i,h⟩ <;> simp [h,BandSites.Role.root] at empty ⊢
    obtain ⟨z,i,hr⟩ := tab.entries r a arr
    rw [same] at arr
    obtain ⟨a',j,hw⟩ := tab.entries w a arr
    subst r
    subst w
    exact entries_eq W k l N f B h T y t b R near A J names u pos read mark slots
      p hp z a' i j day eq
  exact tab.unique r w left empty same

include read tab in
theorem both_first (p : ↥T) (hp : p ∈ J) (r w : Fin m)
    (left : Front W k l N f B h T t b R A J names u p r)
    (right : Front W k l N f B h T t b R A J names u p w) (eq : names p r = names p w) : r = w := by
  obtain ⟨i,hi,_⟩ := left
  obtain ⟨j,hj,_⟩ := right
  obtain ⟨a,rfl⟩ := tab.markers r i hi
  obtain ⟨c,rfl⟩ := tab.markers w j hj
  exact congrArg pos.marker (inject_marks k W.layout.first.val l N f B h T J names pos
    read p hp eq)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.both_regular
#print axioms MarkerTerms.Menus.Book.Run.both_first
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
