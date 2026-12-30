import HeavyTiePairs2752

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

include data read loc tab in
theorem guard_eq (p : ↥T) (hp : p ∈ J) (r w : Fin m)
    (guard : (W.layout.atSite (u.p r).val).role = .guard)
    (day : u.date r = u.date w) (eq : names p r = names p w) : r = w := by
  obtain ⟨j,rfl⟩ := tab.guards r guard
  by_cases g : (W.layout.atSite (u.p w).val).role = .guard
  · obtain ⟨i,rfl⟩ := tab.guards w g
    exact congrArg pos.guard (distinct_guard W k l N f B h T J names pos read p hp eq)
  have date : u.date w = 44 := by rw [← day,loc.date,guard,BandSites.Role.date]
  have fr : Tips.Front44 k (unpack q (t p)).2 W.layout.first (W.layout.atSite (u.p w).val) := by
    rcases tab.split p hp w with bad|first|reg
    · contradiction
    · exact front_age W k l N f B h T t b R A J names u p w first
    intro i role
    exact False.elim (reg.2 (by rw [role,BandSites.Role.root]))
  exact False.elim (tested_apart W k l N x f B h T S v y s d t b R A J names u
    data pos read loc p hp j w date (tab.safe p hp w) fr g eq)

include data read slots loc tab in
theorem strict (sorted : Monotone u.date) (p : ↥T) (hp : p ∈ J) (r w : Fin m)
    (lt : r < w) (eq : names p r = names p w) : u.date r < u.date w := by
  refine lt_of_le_of_ne (sorted lt.le) fun day => ?_
  have guard := guard_eq W k l N x f B h T S v y s d t b R A J names u
    data pos read loc tab p hp
  have cross := mixed W k l N x f B h T S v y s d t b R near A J names u data pos read mark slots loc tab p hp
  rcases tab.split p hp r with g|first|reg
  · exact lt.ne (guard r w g day eq)
  · rcases tab.split p hp w with g|first'|reg'
    · exact lt.ne (guard w r g day.symm eq.symm).symm
    · exact lt.ne (both_first W k l N f B h T t b R A J names u pos read tab
        p hp r w first first' eq)
    exact cross w r reg' first day.symm eq.symm
  rcases tab.split p hp w with g|first|reg'
  · exact lt.ne (guard w r g day.symm eq.symm).symm
  · exact cross r w reg first day eq
  exact lt.ne (both_regular W k l N f B h T y t b R near A J names u pos read mark slots
    loc tab p hp r w reg reg' day eq)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.guard_eq
#print axioms MarkerTerms.Menus.Book.Run.strict
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
