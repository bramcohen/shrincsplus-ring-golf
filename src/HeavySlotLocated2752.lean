import HeavySlotSafe2752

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

theorem locate_slots (own : W.Owned) (sink : ∀ g ∈ R, (W.layout.atSite g).role.root = none)
    (ok : cs ∈ Donor.Codes.choices W.scheme (W.allMenus free M).reverse)
    (rows : Passing W k l N f B T t A J (xs:=xs) (ys:=ys) cs)
    (early : W.layout.first.val < 36)
    (date : ∀ w, u.date w = (W.layout.atSite (u.p w).val).role.date)
    (real : ∀ p ∈ J, ∀ w, Ledger.Physical (Event.path k (unpack q (t p)).2) W.layout.first
      (W.layout.atSite (u.p w).val))
    (late : ∀ p ∈ J, ∀ r : Turn, r.val ∈ Paid.dates W.layout.first.val free M → r.val = 43 →
      Tips.LastBook W k (unpack q (t p)).2 r)
    (hits : ∀ p ∈ J, ∀ w, Hits W k l N f B T t R A u.p p w (names p w)) :
    W.Located k l N f B T t b R A J names u := by
  refine ⟨early,date,real,?_,?_⟩
  · intro p hp
    exact kept_slots W k l N f free B T t R A J u.p M cs own sink ok rows early p (late p hp)
  intro p hp w
  rw [date]
  exact hits p hp w
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.locate_slots
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
