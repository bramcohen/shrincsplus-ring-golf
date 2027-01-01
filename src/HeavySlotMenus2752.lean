import HeavySlotOuter2752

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

theorem move_grid (grid : Tips.Grid35 W k a z q) : Tips.Grid35 W k r z q := by
  obtain ⟨g,h⟩ := grid
  exact ⟨move_poly W k eq z g,h⟩

theorem move_last (last : Tips.LastBook W k a z) : Tips.LastBook W k r z := by
  obtain ⟨name,h⟩ := last
  refine ⟨name,?_⟩
  have ht := move_late W k eq z h
  unfold Tips.outerFrame at ht ⊢
  rw [outer_eq k eq z,eq.dir _ z.isLt] at ht
  exact ht

theorem move_menu (menu : W.Coverage (q:=q) k a z) : W.Coverage (q:=q) k r z := by
  refine ⟨transport_single W k eq z menu.single,?_,?_⟩
  · intro after early
    obtain ⟨g⟩ := menu.middle after early
    exact ⟨move_poly W k eq z g⟩
  intro after late
  obtain ⟨frame,i,name,h⟩ := menu.last after late
  exact ⟨frame,i,name,move_late W k eq z h⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.move_grid
#print axioms MarkerTerms.Menus.Book.Run.move_last
#print axioms MarkerTerms.Menus.Book.Run.move_menu
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
