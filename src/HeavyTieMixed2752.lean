import HeavyTieLane2752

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

include data read slots loc tab in
theorem mixed (p : ↥T) (hp : p ∈ J) (r w : Fin m)
    (reg : Regular (W.layout.atSite (u.p r).val) W.layout.first)
    (front : Front W k l N f B h T t b R A J names u p w)
    (day : u.date r = u.date w) (eq : names p r = names p w) : False := by
  have point : (W.layout.atSite (u.p r).val).point = (W.layout.atSite (u.p w).val).point := by
    rw [← loc.pointAt p hp r,← loc.pointAt p hp w,eq,day]
  have dates := (loc.date r).symm.trans (day.trans (loc.date w))
  obtain ⟨⟨a,ha⟩,skip⟩ := reg
  obtain ⟨i,role,z,lo,hi,pin,_,last⟩ := front
  have e := Tips.boundary_only W.layout.first _ _ a k (unpack q (t p)).2
    (loc.physical p hp r) ha (loc.physical p hp w) i role skip z lo hi pin dates point
  subst z
  rw [role,BandSites.Role.date] at dates
  rw [← point] at pin
  obtain ⟨small,hj,case0|case1⟩ := last rfl
  · let j : BandSites.Slot := ⟨W.layout.first.val+1+i.val,by omega⟩
    have er := Tips.arrival_role W.layout.first _ a j k (unpack q (t p)).2 hj
      (loc.physical p hp r) ha i.val small rfl case0.1 dates pin
    obtain ⟨b',g,hr⟩ := tab.entries r j er
    subst r
    exact near_entry W k l N x f B h T S v y s d t b R near A J names u data pos read mark slots p hp w b' g day eq case0.2
  obtain ⟨c,le,j,hj',one,no⟩ := case1
  exact no r (Tips.free_root W.layout.first _ a j k (unpack q (t p)).2 hj
    (loc.physical p hp r) ha i.val c small le hj' one dates pin)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.mixed
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
