import HeavyRunGap2752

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
  (loc : W.Located k l N f B T t b R A J names u)

include data in
theorem site_eq (p : ↥T) (i : Fin q) (r : ℕ) (hr : r ≤ 44) :
    (Target.Owners.path k (tapes k l N f B T p i)).site r =
      (Event.path k ((unpack q (t p)).1 i)).site r := by
  obtain ⟨_,ht⟩ := (data.trial p).residual
  have he : (Reentry.draw k ((unpack q (t p)).1 i)).1 = (tapes k l N f B T p i).1 :=
    congrFun (mem_filter.mp ht).2.1 (.inr i)
  rw [site_before k _ _ hr,← he,drawSite k _ _ hr]

include data loc in
theorem tape_gap (p : ↥T) (hp : p ∈ J) (i : Fin q) (w : Fin m) (hw : names p w = i)
    (lo : ℕ) (hl : lo ≤ 44) (le : lo ≤ u.date w)
    (im : Immediate k (t p) i (u.date w) (W.layout.atSite (u.p w).val).point.val lo
      (Visits.extra u (names p) w))
    (paid : centralCost W k l N f B T t b R A J names u w p i ≤ Visits.extra u (names p) w) :
    Gap k u (names p) (tapes k l N f B T p i) (endAt (center k (t p) i) lo) w := by
  subst i
  have hd : u.date w ≤ 45 := by rw [loc.date]; exact (W.layout.atSite (u.p w).val).limit
  have recvr := receiver W k l N f B T t b R A J names u w p hp loc
  have sep := separated k (t p) (names p w) (u.date w) (W.layout.atSite (u.p w).val).point.val
    lo _ hl le hd recvr (congrArg Fin.val (loc.pointAt p hp w)) im paid
  refine ⟨sep.1,?_⟩
  rw [Visits.leg,site_eq W k l N x f B h T S v y s d t data p _ _ (spec _ _ hl).2.1,
    W.actual_point k l N x f B h T S v y s d t b R A J names u data loc p hp w]
  exact sep.2
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.site_eq
#print axioms MarkerTerms.Menus.Book.Run.tape_gap
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
