import Uniform2752LargeFirstReadEdgeDestination

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

theorem first_normal (w : Path) (j : ℕ) (v : Interval) (i x : ℕ) (hx : x ≤ 2^i)
    (dest : normalTarget w v.start v.src) (nz : firstEdge w j v i x ≠ 0) :
    10 ≤ v.start-j := by
  let b := markerPoint w j i x
  exact normal_min w j (i+1) (leg b v) (first_placed w j i x hx)
    (show j+1+i = j+(i+1) by omega) dest (first_delta w j v i x nz).1

theorem first_guard (w : Path) (j : ℕ) (v : Interval) (i x : ℕ) (hx : x ≤ 2^i)
    (dest : distant w v.start v.src) (nz : firstEdge w j v i x ≠ 0) :
    9 ≤ v.start-j := by
  let b := markerPoint w j i x
  exact guard_placed_min w j (i+1) (leg b v) (first_placed w j i x hx)
    (show j+1+i = j+(i+1) by omega) dest (first_delta w j v i x nz).1

#print axioms first_normal
#print axioms first_guard
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
