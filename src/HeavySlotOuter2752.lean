import HeavySlotRepresentative2752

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
variable {a r : Ticket} (eq : CommonPath (Event.path k a) (Event.path k r))
  (z : Turn)
include eq

theorem outer_eq :
    Contacts.Cover.outer (Event.path k a) z.val = Contacts.Cover.outer (Event.path k r) z.val := by
  unfold Contacts.Cover.outer Sibling
  rw [eq.site _ z.isLt.le,eq.dir _ z.isLt]

theorem transport_single (one : W.Singletons k a z) : W.Singletons k r z := by
  constructor
  · intro live
    obtain ⟨i,role,pt,wt⟩ := one.direct live
    refine ⟨i,role,?_,wt⟩
    rw [pt]
    unfold Contacts.Cover.siteD
    rw [eq.site _ z.isLt.le,eq.dir _ z.isLt]
  intro live
  obtain ⟨i,role,pt,wt⟩ := one.outer live
  refine ⟨i,role,?_,wt⟩
  rw [pt]
  unfold Contacts.Cover.siteO Sibling
  rw [eq.site _ z.isLt.le,eq.dir _ z.isLt]

def move_poly {q : ℕ} (b : W.PolynomialSites (q:=q) k a z) : W.PolynomialSites (q:=q) k r z :=
  ⟨b.frame,b.outer.trans (outer_eq k eq z),b.key,b.S,b.grid,b.z,b.v,b.d,b.vz,b.book,
    b.K,b.hu,b.c,b.eq,b.ok,b.fam,b.wt⟩

theorem move_late {frame : FrameOf} {i : ℕ} {name : EndTree.Mark → X}
    (late : W.LateSites k a z frame i name) : W.LateSites k r z frame i name :=
  ⟨late.valid,late.outer.trans (outer_eq k eq z),late.role,late.positions,late.fam,late.wt⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.outer_eq
#print axioms MarkerTerms.Menus.Book.Run.transport_single
#print axioms MarkerTerms.Menus.Book.Run.move_late
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
