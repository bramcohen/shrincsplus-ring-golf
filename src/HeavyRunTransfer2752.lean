import HeavyRunBlock2752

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
variable (sorted : Monotone u.date) (w : Fin m) (p a : ↥T) (hp : p ∈ J) (ha : a ∈ J)
  (pre : Log.pre w.val (names p) = Log.pre w.val (names a))

include data in
theorem target_site (r : ℕ) (hr : r ≤ 44) :
    (Event.path k (unpack q (t p)).2).site r = (routeOf k x).site r := by
  obtain ⟨_,ht⟩ := (data.trial p).residual
  have he : (Reentry.draw k (unpack q (t p)).2).1 = x :=
    congrFun (mem_filter.mp ht).2.1 (.inl ())
  rw [← he,drawSite k _ _ hr]

include data slots read sorted hp ha pre in
theorem copy_center (i : Fin q) (r : ℕ) (hr : r < 44)
    (old : r+4 ≤ u.date w) (c : center k (t p) i r) :
    center k (t a) i r ∧ Event.turn ((unpack q (t p)).1 i) r =
      Event.turn ((unpack q (t a)).1 i) r := by
  obtain ⟨z,j,rfl⟩ := coordinate r hr
  have le : 4*z.val+4 ≤ u.date w := by unfold time at old; omega
  have eq := completed W k l N x f B h T S v y s d t b R near A J names u data pos read mark
    slots sorted w p a hp ha pre z le
  obtain ⟨lane,hl⟩ := participant W k l N x f B h T S v y s d t data p i z j.val (by omega) c
  have left := (data.trial p).observed z lane
  have right := (data.trial a).observed z lane
  rw [hl] at left
  rw [← eq,hl] at right
  have bounds := (Meeting.interval_iff _ _ _ _ _ left.1 j.val (by omega)).mp c
  change ((y z).2 lane).1.val ≤ j.val ∧ j.val ≤
    Read.stop ((y z).2 lane).1 (Meeting.bits (Event.turn (unpack q (t p)).2) (4*z.val))
      (Meeting.bits (Event.turn ((unpack q (t p)).1 i)) (4*z.val)) at bounds
  rw [left.2.1,← Read.stop_eq left.2.2] at bounds
  have mem : j ∈ Read.reads ((y z).2 lane).1 (Reference.word k x z) ((y z).2 lane).2.2 :=
    mem_filter.mpr ⟨mem_univ _,bounds⟩
  obtain ⟨hc,hb⟩ := central k _ _ _ _ _ _ right j mem
  exact ⟨hc,(central k _ _ _ _ _ _ left j mem).2.trans hb.symm⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.target_site
#print axioms MarkerTerms.Menus.Book.Run.copy_center
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
