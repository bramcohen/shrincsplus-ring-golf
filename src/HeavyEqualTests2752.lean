import HeavyEqualSafe2752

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

include data read loc in
theorem tested_apart (p : ↥T) (hp : p ∈ J) (j : Fin N.val) (w : Fin m)
    (date : u.date w = 44)
    (keep : Tips.Interior44 (Event.path k (unpack q (t p)).2) (W.layout.atSite (u.p w).val))
    (front : Tips.Front44 k (unpack q (t p)).2 W.layout.first (W.layout.atSite (u.p w).val))
    (ng : (W.layout.atSite (u.p w).val).role ≠ .guard) :
    names p (pos.guard j) ≠ names p w := by
  intro eq
  have safe := Tips.safe44 _ _ _ _ loc.early (loc.physical p hp w) keep front
    ((loc.date w).symm.trans date) ng
  have point := loc.pointAt p hp w
  rw [date] at point
  rw [← point] at safe
  obtain ⟨_,mem⟩ := (data.trial p).residual
  obtain ⟨_,_,_,_,_,align⟩ := (mem_filter.mp mem).2
  exact Tips.apart safe (Tips.tested k p.val.1.val.2.1 d (t p) align (names p w)
    (.inr (.inr j)) (congrArg Sum.inr ((read.guard p hp j).trans eq)))

include read in
theorem distinct_guard (p : ↥T) (hp : p ∈ J) : Function.Injective (names p ∘ pos.guard) := by
  intro i j eq
  have e := (read.guard p hp i).trans (eq.trans (read.guard p hp j).symm)
  exact Sum.inr.inj (p.val.1.val.2.1.injective e)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.tested_apart
#print axioms MarkerTerms.Menus.Book.Run.distinct_guard
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
