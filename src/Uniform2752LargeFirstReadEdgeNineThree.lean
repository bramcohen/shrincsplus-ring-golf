import Uniform2752LargeFirstReadEdgeNineSum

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

open Sieve.Large

theorem nine_three (w : Path) (j : ℕ) (v : Interval) (dest : distant w v.start v.src)
    (nine : v.start-j = 9) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs)
    (early : S ⊆ Direct.early) :
    ∑ x ∈ S, arcEdge w j v x ≤ 15 / 2048 := by
  have cap : ∀ x ∈ Direct.early, Direct.raw 9 x ≤ 15 := by decide +kernel
  have bound (x : Arc) (hx : x ∈ S) (_ : Direct.far x) (nz : arcEdge w j v x ≠ 0) :
      arcEdge w j v x / 1 ≤ 15 / 2048 := by
    rw [div_one]
    refine (nine_raw w j v nine x nz).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact_mod_cast cap x (early hx)
  simpa only [div_one] using nine_single w j v dest nine S m ok
    (early.trans Direct.early_sub) (fun _ => 1) (15/2048) (by norm_num) bound

#print axioms nine_three
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
