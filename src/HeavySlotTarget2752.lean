import HeavySlotOccupant2752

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
variable (ord : Fin m ≃ ↥(A ∪ R))
open Sequence

def Hits (p : ↥T) (w : Fin m) (i : Fin q) :=
  (Event.path k ((unpack q (t p)).1 i)).site (W.layout.atSite (ord w).val).role.date = (W.layout.atSite (ord w).val).point

def Pins (p : ↥T) :=
  ∀ a, let g := W.layout.atSite (ord (pos.marker a)).val
    g.role.date = W.layout.first.val+1+pickAge xs ys a ∧
    (firstFrame k (unpack q (t p)).2 W.layout.first.val).atSite (pickAge xs ys a)
      g.point (1024+coordX xs ys a)

include data in
theorem pin_hit (p : ↥T) (pin : Pins W k l N f B T t R A pos ord p)
    (e : Pick xs ys ↪ Fin q) (eq : p.val.1.val.2.2 = ⟨xs,ys,e⟩) (a : Pick xs ys) :
    Hits W k l N f B T t R A ord p (pos.marker a) (e a) := by
  have pass := (data.trial p).good.2.2.2
  rw [eq] at pass
  unfold Hits
  rw [(pin a).1]
  exact unique_site (pass a).2.2 (pin a).2

include data in
theorem guard_hit (p : ↥T) (a : Fin N.val)
    (date : (W.layout.atSite (ord (pos.guard a)).val).role.date = 44)
    (point : (W.layout.atSite (ord (pos.guard a)).val).point =
      (Event.path k (unpack q (t p)).2).site 44 + (d a).val) :
    Hits W k l N f B T t R A ord p (pos.guard a) (p.val.1.val.2.1 (.inr a)) := by
  obtain ⟨_,mem⟩ := (data.trial p).residual
  obtain ⟨_,_,_,_,_,align⟩ := (mem_filter.mp mem).2
  rw [Hits,date,point]
  exact align (.inr (.inr a))
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.pin_hit
#print axioms MarkerTerms.Menus.Book.Run.guard_hit
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
