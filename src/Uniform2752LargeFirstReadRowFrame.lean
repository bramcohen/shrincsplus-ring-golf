import Uniform2752LargeFirstReadProtected
import Uniform2752LargeFirstReadStaticSites
import Uniform2752LargeFirstReadRowTests
import Uniform2752LargeFirstReadRowLayout
import Uniform2752LargeFirstReadPointFacts

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix UnionLaw BoundaryFrame
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {G N L : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
    {A : Finset (ℕ × ℕ)} (j : ℕ) (ages : G → ℕ) (coords : G → ℤ) (δ : Fin h → Shift)
    (fallback : Fin q) (labels : L → Fin 11 → Option (Fin q))
    (date : N → ℕ) (near : L → N → Fin q)
    (D : Finset (RowData k q h t c L (↥A) G))

local notation "pathR" => Event.path k r
local notation "row" => p.readRows k t r S c x fallback labels
  (observationPoint A (markerDate j ages) (markerSource pathR j ages coords)
    (guardSource pathR δ)) date near

structure PlacedRows (k : Fin 3) (r : Ticket) (j : ℕ) (ages : G → ℕ) (coords : G → ℤ)
    (δ : Fin h → Shift) (D : Finset (RowData k q h t c L (↥A) G)) : Prop where
  early : j < 36
  young : ∀ z, ages z ≤ 8
  dates : ∀ v ∈ A, datedSite (Event.path k r) v
  static : ∀ v ∈ A, v.2 ≠ Rank.arrivalSite (Event.path k r) v.1 ∧
    Donor.normalTarget (Event.path k r) v.1 v.2
  markers : ∀ i ∈ D, ∀ z, (frame (Event.path k r) j).marker (bundle45 k i.1.1)
    (j+1) (ages z) (coords z) (i.2.2 z)
  ordinary : ∀ i ∈ D, realizes (bundle45 k i.1.1) A i.2.1
  shift : ∀ i ∈ D, ∀ g, (bundle45 k i.1.1).pos (i.1.2.2.1 g) 44 - (Event.path k r).site 44 =
    0 + siteOf (δ g)
  separate : ∀ i ∈ D, Function.Injective (fun z : Points G A h =>
    (pointDate (markerDate j ages) z,pointLabel i.2.2 i.2.1 i.1.2.2.1 z))

variable (sites : PlacedRows k r j ages coords δ D)
include sites

theorem placed_geometry (live : D.Nonempty) :
    PositionedSites pathR A (markerDate j ages) (markerSource pathR j ages coords)
      (guardSource pathR δ) := by
  obtain ⟨i,hi⟩ := live
  exact static_sites pathR j δ ages coords sites.early sites.young (bundle45 k i.1.1) i.2.2
    (sites.markers i hi) A (fun v hv => ⟨(sites.dates v hv).1,sites.static v hv⟩)

#print axioms placed_geometry
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
