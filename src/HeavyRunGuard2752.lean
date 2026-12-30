import HeavyRunImmediate2752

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
theorem guard_last (p : ↥T) (hp : p ∈ J) (j : Fin N.val) (w : Fin m)
    (day : u.date (pos.guard j) = 44) (lt : u.date (pos.guard j) < u.date w)
    (same : names p (pos.guard j) = names p w) : False := by
  have limit := (W.layout.atSite (u.p w).val).limit
  rw [← loc.date w] at limit
  have date : u.date w = 45 := by omega
  have tip := Tips.retained45 _ _ _ loc.early (loc.physical p hp w) (loc.keep p hp w)
    ((loc.date w).symm.trans date)
  have point := loc.pointAt p hp w
  rw [date] at point
  rw [← point] at tip
  obtain ⟨_,mem⟩ := (data.trial p).residual
  obtain ⟨_,_,_,_,_,align⟩ := (mem_filter.mp mem).2
  exact Tips.untested k p.val.1.val.2.1 d (t p) align (names p w) tip (.inr (.inr j))
    (congrArg Sum.inr ((read.guard p hp j).trans same))

include data loc in
theorem edge_gap (p : ↥T) (hp : p ∈ J) (r w : Fin m) (eq : names p r = names p w)
    (lt : u.date r < u.date w)
    (pay : (Ledger.connection (W.layout.atSite (u.p r).val)
      (W.layout.atSite (u.p w).val)).delta ≤ Visits.extra u (names p) w) :
    Gap k u (names p) (tapes k l N f B T p (names p w)) (u.date r) w := by
  have src := W.actual_point k l N x f B h T S v y s d t b R A J names u data loc p hp r
  rw [eq] at src
  refine ⟨lt,?_⟩
  rw [Visits.leg,src,W.actual_point k l N x f B h T S v y s d t b R A J names u
    data loc p hp w,loc.date r,loc.date w]
  exact pay
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.guard_last
#print axioms MarkerTerms.Menus.Book.Run.edge_gap
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
