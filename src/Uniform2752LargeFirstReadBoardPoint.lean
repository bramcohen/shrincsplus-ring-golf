import Uniform2752LargeFirstReadBoardImages

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Contacts.Sieve.Large Contacts.Sieve.Small
namespace Board
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

open BoundaryFrame UnionLaw
variable {y : Bundle P}

def markerPoint (w : Path) (j i x : ℕ) : Interval :=
  atPoint (j+1+i) (absolute (frame w j) i (1024+(x : ℤ)))

theorem point_large (w : Path) (j : ℕ) (x : ↥y.1.toFinset) :
    atMarker w j y (.inl (largeIndex y.1 x)) =
      markerPoint w j x.val.1.val x.val.2.val := by
  simp only [atMarker,markerDate,markerSource,Contacts.Sieve.Small.age,coordX,
    large_get,markerPoint]

theorem point_small (w : Path) (j : ℕ) (i : Fin (P.len y.1)) :
    atMarker w j y (.inr (smallIndex y i)) =
      markerPoint w j (6+(y.2 i).1.val) (y.2 i).2.val := by
  simp only [atMarker,markerDate,markerSource,Contacts.Sieve.Small.age,coordX,
    small_get,markerPoint]

#print axioms point_large
#print axioms point_small
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
