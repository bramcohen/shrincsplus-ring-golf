import HeavyLogRange2752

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

structure Located : Prop where
  early : W.layout.first.val < 36
  date : ∀ w, u.date w = (W.layout.atSite (u.p w).val).role.date
  physical : ∀ p ∈ J, ∀ w, Ledger.Physical (Event.path k (unpack q (t p)).2) W.layout.first
    (W.layout.atSite (u.p w).val)
  keep : ∀ p ∈ J, ∀ w, Tips.Retains (Event.path k (unpack q (t p)).2)
    (W.layout.atSite (u.p w).val)
  pointAt : ∀ p ∈ J, ∀ w,
    (Event.path k ((unpack q (t p)).1 (names p w))).site (u.date w) =
      (W.layout.atSite (u.p w).val).point

variable (data : Rows k W.layout.first.val l N x f B h T S v y s d t)
  (loc : W.Located k l N f B T t b R A J names u)
include data loc

theorem actual_point (p : ↥T) (hp : p ∈ J) (w : Fin m) :
    (Target.Owners.path k (tapes k l N f B T p (names p w))).site (u.date w) =
      (W.layout.atSite (u.p w).val).point := by
  have e := loc.pointAt p hp w
  rw [loc.date] at e ⊢
  exact Tips.record (data.trial p) _ loc.early (loc.physical p hp w)
    (loc.keep p hp w) (names p w) e

theorem fixed_point (p : ↥T) (hp : p ∈ J) (w : Fin m) :
    sameAt k (imageAt k l N f B T J names (names p) (names p w))
      (tapes k l N f B T p (names p w)) (u.date w) := by
  intro a ha
  obtain ⟨r,hr,e,rfl⟩ := from_image k l N f B T J names (names p) _ ha
  have hr' := W.actual_point k l N x f B h T S v y s d t b R A J names u data loc r hr w
  rw [e] at hr'
  exact hr'.trans (W.actual_point k l N x f B h T S v y s d t b R A J names u data loc p hp w).symm
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.actual_point
#print axioms MarkerTerms.Menus.Book.fixed_point
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
