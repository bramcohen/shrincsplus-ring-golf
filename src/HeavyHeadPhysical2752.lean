import HeavyHeadGuard2752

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
open Contacts.RootElim
variable (B : Book X)

open Contacts.Sieve Contacts.Sieve.Large.Direct.Late
variable (f : View) {x : X → Arc} {a : X → ℚ} {E : Finset X}

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Contacts.Sieve.Columns

namespace Destination
variable (p : Path) (j : BandSites.Slot) (y : BandSites.Site)
theorem edge_nn (u : BandSites.Site) : 0 ≤ physicalEdge u y := by
  unfold physicalEdge
  split
  · exact le_rfl
  exact Leg.nonneg _

theorem edge_le (u : BandSites.Site) : physicalEdge u y ≤ (Ledger.connection u y).delta := by
  unfold physicalEdge
  split
  · exact Leg.nonneg _
  exact le_rfl

def fee (tr : Bool) (i : X) :=
  B.headInterior (view p B.layout.first) tr i + B.headDirect (view p B.layout.first) tr i

theorem fee_eq (tr : Bool) (i : X) : fee B p tr i * 2048 =
    Ledger.first tr (decide ((B.layout.atSite i).role = .guard))
      ((B.layout.atSite i).role.date-B.layout.first.val) :=
  B.head_fee (view p B.layout.first) tr i rfl

theorem fee_nn (tr : Bool) (i : X) : 0 ≤ fee B p tr i :=
  add_nonneg (div_nonneg (View.interior_nn _ _ _) (by norm_num))
    (div_nonneg (View.direct_nn _ _ _) (by norm_num))

theorem mixed (real : ∀ i, Ledger.Physical p B.layout.first (B.layout.atSite i))
    (edge : ∀ i l, B.edge i l = physicalEdge (B.layout.atSite i) (B.layout.atSite l))
    {J : Finset X} (t : B.Bundle (view p B.layout.first) J x)
    {R : ℚ} (grid : (t.assemble R).Grid)
    {N : X → ℕ} {q : X → ℚ} (num : B.Numbered N) (up : B.Quoted q R) :
    jointHeads B.principal (clipped q N) (fee B p false) := by
  refine t.heads R grid (fun i => allowed p _ _ (real i)) ?_ num up
  intro i l
  rw [edge]
  exact cap p _ _ _ (real i) (real l)
end Destination

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Destination.edge_nn
#print axioms MarkerTerms.Menus.Book.Destination.edge_le
#print axioms MarkerTerms.Menus.Book.Destination.fee_eq
#print axioms MarkerTerms.Menus.Book.Destination.fee_nn
#print axioms MarkerTerms.Menus.Book.Destination.mixed
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
